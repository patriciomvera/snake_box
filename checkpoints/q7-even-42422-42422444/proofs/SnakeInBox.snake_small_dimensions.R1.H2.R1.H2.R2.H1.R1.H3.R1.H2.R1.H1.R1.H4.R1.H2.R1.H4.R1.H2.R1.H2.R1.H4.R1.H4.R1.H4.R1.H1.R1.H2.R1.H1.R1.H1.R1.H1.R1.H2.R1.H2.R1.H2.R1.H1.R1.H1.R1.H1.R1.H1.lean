import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34855 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963870381587218439) (lf 1071984264998666266) (lf 155653)) (node (lf 1368103) (lf 1080958476085575724) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 963886875604074580) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7674512142180183867400) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 6346436651858344083484) (lf 1044939578295173158) (lf 1155211)) (node (lf 95119232770189) (lf 954868686199095348) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 137998776573974) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 1116998271174115356) (lf 1071984267817238596) (lf 14161191059)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 1130507970141470742) (lf 6510288981) (lf 6510288981)) (node (lf 3211591) (lf 891789696731185164) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 105564391374888) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935550638) (lf 136347495727162) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 1130525563669954602) (lf 61029808365607) (lf 61029808365607)) (node (lf 3219847) (lf 765694402843901974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 12885377035) (lf 936853181466918944) (lf 1204363)) (node (lf 22542605918217) (lf 9150503889449974857772) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 1117009263874326612) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224480056518695862450) (lf 8191029983444245594120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 864785696924467228) (lf 7453340383171314171946) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 1130493675550572552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277079) (lf 8191246156226359771144) (lf 3277079) (lf 3277079))) (node (node (lf 117110136348821) (lf 85768752889884) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 1130512368456482842) (lf 136354476007638) (lf 136354476007638)) (node (lf 3424597) (lf 7969903243938975268876) (lf 3424597) (lf 3424597))) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1117009268706312276) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 1130525565012131902) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 819740903148535836) (lf 7453232285785140805654) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 10000343173) (lf 112159514984524) (lf 999917870841004064) (lf 10000343173)) (node (lf 128104984289445) (lf 94565114347564) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 1117010363385954390) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 6125057697579801018376) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 810733701947621404) (lf 7674737344151785357360) (lf 1302663)) (node (lf 62125695672337) (lf 136351522422836) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130485979237498892) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 666609712812425228) (lf 3227943) (lf 3227943))) (node (node (lf 7896026205551422750854) (lf 9150359772062875484200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 1116992771199909942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160269340878) (lf 138003205521440) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457381) (lf 7674539170375017906196) (lf 3457381) (lf 3457381))) (node (node (lf 6509830161) (lf 1080956277062680616) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289283) (lf 1080987068757049440) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 1130522267282505802) (lf 7449927727) (lf 7449927727)) (node (lf 92368305700904) (lf 8191210135125922136086) (lf 92368305700904) (lf 92368305700904)))) (node (node (node (lf 1630343) (lf 1138794) (lf 7674737337554715590692) (lf 1630343)) (node (lf 783720904639398026) (lf 819754094939258932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 123152416669792) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 8191102041038283653128) (lf 2056413) (lf 2056413))) (node (node (lf 5436088337) (lf 954848888547131420) (lf 1044949475510583358) (lf 5436088337)) (node (lf 132504104607917) (lf 100062403706934) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 137998641659924) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375413) (lf 6493929530858903093260) (lf 3375413) (lf 3375413))) (node (node (lf 5972959241) (lf 7822239234749645635624) (lf 5972959241) (lf 5972959241)) (node (lf 11584834534455804051482) (lf 112156897542202) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1013431976714764496) (lf 1130511269750145062) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3441009) (lf 1044939577087213588) (lf 3441009) (lf 3441009))) (node (node (lf 29140078370853) (lf 819749694074175532) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570228358) (lf 9150539935839179931724) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507192074449) (lf 6272523563778688778248) (lf 132507192074449) (lf 132507192074449)) (node (lf 98965375107124) (lf 738675003700281370) (lf 98965375107124) (lf 98965375107124))))) (node (node (node (node (lf 286739) (lf 1008906381149601846) (lf 999889283538255904) (lf 286739)) (node (lf 88859811120685952419553286) (lf 963875884916981804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 131955623329876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023669) (lf 8781316786604770230280) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 864783497901178908) (lf 7453376409769309945894) (lf 1155085)) (node (lf 792728653582860428) (lf 105565196681268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 138001997799494) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 1044939576281907208) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 954848889621086236) (lf 7969930297422576746566) (lf 12013756563)) (node (lf 12282388627) (lf 7896161326730020814902) (lf 12282388627) (lf 12282388627)) (node (lf 729173) (lf 1130517865746268182) (lf 729173) (lf 729173)) (node (lf 3424585) (lf 7231889365801174908940) (lf 3424585) (lf 3424585))) (node (node (lf 10478020867438799912972) (lf 1116998271979421736) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015575691422) (lf 131948912394298) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219110) (lf 1130511270421233712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441021) (lf 909809593067241494) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597587) (lf 123151745236999) (lf 1071961172301299744) (lf 1597587)) (node (lf 3288670245) (lf 954857685848326188) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 14362116182) (lf 130305886871693) (lf 130305886871693)) (node (lf 958517) (lf 6051225685288554807304) (lf 958517) (lf 958517))) (node (node (lf 253969) (lf 774704904525938716) (lf 1044942877098541098) (lf 253969)) (node (lf 11879702699) (lf 9150539922645040398388) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1130507969201946632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 7969903241739952013320) (lf 3293467) (lf 3293467))) (node (node (lf 954862087519248530) (lf 1116978477548781596) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309015) (lf 12214681654) (lf 4228309015) (lf 4228309015)) (node (lf 15101304989) (lf 1130525562596212762) (lf 15101304989) (lf 15101304989)) (node (lf 3408215) (lf 675621310113693716) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 117660629942358) (lf 13624729795) (lf 13624729795)) (node (lf 131957301805228) (lf 1130514570298343492) (lf 131957301805228) (lf 131957301805228)) (node (lf 85770967498780) (lf 8781397859094644441110) (lf 85770967498780) (lf 85770967498780)))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 7231871364596804927524) (lf 11074117765)) (node (lf 1044931881915957412) (lf 1080958476085936172) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302214727) (lf 131956428636256) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 864791194482688028) (lf 7453367415764194721854) (lf 1695903)) (node (lf 11216124826914795126800) (lf 9150593965840568942644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1130494775330652172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162411) (lf 6493920523659648335884) (lf 3162411) (lf 3162411))) (node (node (lf 2214780937) (lf 7527082322370501181480) (lf 2214780937) (lf 2214780937)) (node (lf 8120623157) (lf 116561118134330) (lf 8120623157) (lf 8120623157)) (node (lf 122609909481630) (lf 1130494776941264932) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408231) (lf 882786895388737556) (lf 3408231) (lf 3408231))) (node (node (lf 2885984291) (lf 6715425585324827770924) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 131954281152612) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957436039342) (lf 1130525566220091472) (lf 131957436039342) (lf 131957436039342)) (node (lf 1116985075625295912) (lf 7453367393773962166294) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 335881) (lf 9329000548) (lf 1044953871812329508) (lf 335881)) (node (lf 1417261) (lf 9150404814656219037748) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 1080987063388258400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986733119) (lf 7231889363602151653384) (lf 7986733119) (lf 7986733119))) (node (node (lf 14026940557) (lf 85769020981276) (lf 1071984267414585406) (lf 14026940557)) (node (lf 132503030800529) (lf 918839889314283574) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571270) (lf 1130507970007253012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522869) (lf 7969669056758351577100) (lf 3522869) (lf 3522869))) (node (node (lf 32437673631771) (lf 819747498003709992) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 1117009263874179130) (lf 4094124077) (lf 4094124077)) (node (lf 123709823844560) (lf 1130522264866586662) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359091) (lf 7969876226739257507860) (lf 3359091) (lf 3359091))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 136353133035596) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856689) (lf 7453115184498247565320) (lf 132507057856689) (lf 132507057856689)) (node (lf 954862086377865268) (lf 891797393312579610) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 1106053) (lf 100064618692662) (lf 909820588183601184) (lf 1106053)) (node (lf 6715398561535624495238) (lf 105564659826732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113263389532298) (lf 8855446078252865290324) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023651) (lf 6124994647185017716744) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 8264898035527627112476) (lf 1044946175365038118) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1116998272784728116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 666607519493423112) (lf 5839167571) (lf 5839167571)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 5704491029) (lf 117658213859356) (lf 1044953874094030918) (lf 5704491029)) (node (lf 4094074901) (lf 954863183406465078) (lf 4094074901) (lf 4094074901)) (node (lf 8120967257) (lf 1130534358420930582) (lf 8120967257) (lf 8120967257)) (node (lf 3244363) (lf 7969786150348663422988) (lf 3244363) (lf 3244363))) (node (node (lf 120956816408724) (lf 918826689671823400) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953567408) (lf 963882483328925772) (lf 12953567408) (lf 12953567408)) (node (lf 136355549880488) (lf 1130522265537675312) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359103) (lf 127553415413782) (lf 3359103) (lf 3359103)))) (node (node (node (lf 872488965) (lf 9329000506) (lf 1071964470836232224) (lf 872488965)) (node (lf 10920688686960707141640) (lf 963864884968865836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 130305886822541) (lf 136353804124246) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 855758700152094728) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 810733698726395932) (lf 8191264189316566958122) (lf 1187979)) (node (lf 11745452199) (lf 963869283149594676) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130514566271811592) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 7969930263337716285448) (lf 3211553) (lf 3211553))) (node (node (lf 5838921751) (lf 864785697729773608) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841255) (lf 1008906378935009334) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008927826794610844) (lf 137999849668640) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3318163) (lf 1044917586854330388) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1572964) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 1130534361507938372) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116978478823964700) (lf 7969759134248457289750) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13221798021) (lf 117657073172566) (lf 1044926384021225508) (lf 13221798021)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 16107044964) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 8191093033839028895752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1044942878440718398) (lf 1140957193)) (node (lf 132503030849709) (lf 98963160875060) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110882003) (lf 1130511268005314572) (lf 122610110882003) (lf 122610110882003)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 5972877321) (lf 8264952085320225423400) (lf 5972877321) (lf 5972877321)) (node (lf 434217) (lf 12885721146) (lf 434217) (lf 434217)) (node (lf 53332689952801) (lf 1130512369127571492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391851) (lf 7453223277486374420500) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 6912794691) (lf 136352327729254) (lf 6912794691) (lf 6912794691)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385)) (node (lf 94567328596012) (lf 7674737329858134196246) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 756683911430455428) (lf 9329000550) (lf 1044928583178731558) (lf 756683911430455428)) (node (lf 33538124898341) (lf 12080070708) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 136347495743588) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014640521278) (lf 1044928581165465608) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1204243) (lf 954868684588482588) (lf 1044943978355015748) (lf 1204243)) (node (lf 8855301943827497320592) (lf 1008911881861857334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 1130534358286712852) (lf 1777753) (lf 1777753)) (node (lf 3359035) (lf 7010456379322219577356) (lf 3359035) (lf 3359035))) (node (node (lf 10404224882845128286218) (lf 92365688094760) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094009373) (lf 819258) (lf 4094009373) (lf 4094009373)) (node (lf 15235301538) (lf 1130500274902138922) (lf 15235301538) (lf 15235301538)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 99517413531813) (lf 8855256905078282829868) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 112157031956556) (lf 5973352517) (lf 5973352517)) (node (lf 1085498367919587504) (lf 666607513789169672) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 1116991672695062580) (lf 1044926383350136858) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1597573) (lf 1116992771199516679) (lf 1071953475719790624) (lf 1597573)) (node (lf 819750800901554310) (lf 7822338316140471222316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1080980466318475348) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 7305586267904576503816) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 9150341751067296202780) (lf 1071984265803972646) (lf 112710479093893)) (node (lf 4228259887) (lf 8855355988668131672116) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1130485978969063432) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 8781532959386884407304) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1008892085149630492) (lf 1044953874765119568) (lf 117108525670547)) (node (lf 134152566751396) (lf 963870382527004726) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930391) (lf 1130496975293464602) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490125) (lf 7453367388276404027404) (lf 3490125) (lf 3490125))) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 116561118265428) (lf 5033730115) (lf 5033730115)) (node (lf 136355549880488) (lf 1130512370872401982) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473791) (lf 6493992586751244533782) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 1573003) (lf 936859778536783904) (lf 1409392645)) (node (lf 97318121824393) (lf 136350985551916) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898132620) (lf 117654858530902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 936823494652723208) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 7896017197248293535772) (lf 7231979457584931782704) (lf 1695889)) (node (lf 16040452263) (lf 12080414772) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 138004279656456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260709) (lf 1044953869933281288) (lf 3260709) (lf 3260709))) (node (node (lf 819742003734659206) (lf 8264916056523206393896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855784546461073558) (lf 1080963973644058678) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338079) (lf 138001863180320) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 7010456383720266088468) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 9150593959243499175976) (lf 14966841503) (lf 14966841503)) (node (lf 6778626117) (lf 16644571256) (lf 6778626117) (lf 6778626117)) (node (lf 7449960551) (lf 1130525565549002822) (lf 7449960551) (lf 7449960551)) (node (lf 92368305340456) (lf 7305766419586253045782) (lf 92368305340456) (lf 92368305340456)))) (node (node (node (lf 581639) (lf 15033524320) (lf 7969786163542802956324) (lf 581639)) (node (lf 90067113590792198824411146) (lf 7822239241346715402292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 16643981414) (lf 14966989007) (lf 14966989007)) (node (lf 1121531563521933528) (lf 7231871349203642138632) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731785) (lf 8855256896282189807644) (lf 8781541996272953114686) (lf 2214731785)) (node (lf 106114751766697) (lf 9150666023434607001652) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653084887) (lf 1130525561656688652) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211569) (lf 1044916486805815308) (lf 3211569) (lf 3211569))) (node (node (lf 172041) (lf 9150395800859894513704) (lf 172041) (lf 172041)) (node (lf 33539064422427) (lf 136352327729210) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401054597152) (lf 1130534359360454692) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244399) (lf 7453277320681902964756) (lf 3244399) (lf 3244399))) (node (node (lf 15235080355) (lf 810742497637990444) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 8265096220299510841420) (lf 118211393151171) (lf 118211393151171)) (node (lf 1657386792661942320) (lf 5534653800828964536328) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 94567328989228) (lf 7969930271034297679894) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 106507) (lf 136348502524010) (lf 7305766428382346068006) (lf 106507)) (node (lf 11068316686594672508964) (lf 98963160514612) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 123709085573325) (lf 131948912394342) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 7453277314084833198088) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 105563586068508) (lf 1044949475913236548) (lf 5570256915)) (node (lf 3959857203) (lf 1080969475899916342) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 1130493676490096662) (lf 6510288983) (lf 6510288983)) (node (lf 3309887) (lf 738667307118886924) (lf 3309887) (lf 3309887))) (node (node (lf 86871888846986) (lf 954868685393788968) (lf 86871888846986) (lf 86871888846986)) (node (lf 4228341791) (lf 123152013983802) (lf 4228341791) (lf 4228341791)) (node (lf 1603336999258325028) (lf 1130512369530224682) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 693636808134836246) (lf 3449251) (lf 3449251))) (node (node (lf 774711505958748292) (lf 1008900880973905964) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229061658427460) (lf 1117004865827848268) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 974965) (lf 7010429355525432049672) (lf 974965) (lf 974965)) (node (lf 105565330522123) (lf 7453340374375221149722) (lf 105565330522123) (lf 105565330522123)))))) (node (node (node (node (node (lf 286725) (lf 963870384875814966) (lf 747687700647411744) (lf 286725)) (node (lf 56628540153895) (lf 1116987273641410604) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175202411205714526218) (lf 8855401042256591503444) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 7969660047360073564168) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 6641584557038233780252) (lf 8781505954281794551846) (lf 1269899)) (node (lf 97318390243469) (lf 963875885453852724) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 137999045009434) (lf 132505178579089) (lf 132505178579089)) (node (lf 3416479) (lf 7453340364479616499720) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 7674755370644922777670) (lf 10403111059)) (node (lf 12148170915) (lf 918834386253217846) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1130511268676403222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227975) (lf 909804095509102604) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 105564391391272) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550622) (lf 7114375226) (lf 105565935550622) (lf 105565935550622)) (node (lf 56631493189671) (lf 138004279935018) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375485) (lf 855766396733489174) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335435) (lf 475143) (lf 972881979022753824) (lf 1335435)) (node (lf 3288670247) (lf 7896161321232462676012) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1080980466318524500) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 1044917586049024008) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 7822194192156302082076) (lf 7969849217236121141290) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 954862083760619572) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 1130494775062216712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162395) (lf 1044943974328483848) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283269) (lf 85769021325340) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309043) (lf 123157516910646) (lf 4228309043) (lf 4228309043)) (node (lf 136354476007636) (lf 1130514567479771162) (lf 136354476007636) (lf 136354476007636)) (node (lf 3473749) (lf 8191264172823892541452) (lf 3473749) (lf 3473749))) (node (node (lf 2080595991) (lf 8265105207707556298792) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 14362869846) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 138004280098878) (lf 16175177933) (lf 16175177933)) (node (lf 954848892238331932) (lf 7969741119849947774998) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074084997) (lf 1080976070084001868) (lf 127557845057568) (lf 11074084997)) (node (lf 128104447385737) (lf 1080958476085919788) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 15033204832) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6272631650169745866760) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 8855247889082935050268) (lf 1044946176036126768) (lf 1433735)) (node (lf 11215841098488869093392) (lf 1008905279289163828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470535) (lf 1130488178260787212) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 2214780949) (lf 6715425583125804515368) (lf 2214780949) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 1080963973644107830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340830) (lf 138003608223776) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506533) (lf 738671705165398036) (lf 3506533) (lf 3506533))) (node (node (lf 10625756950164884652048) (lf 1080956277062713384) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 1117015865776078944) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 1130525565817438282) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 92368037298216) (lf 1044939577221431318) (lf 92368037298216) (lf 92368037298216)))) (node (node (node (lf 1122313) (lf 16644104312) (lf 7969885242734605287460) (lf 1122313)) (node (lf 95669055742090) (lf 819754095073476660) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972615) (lf 1080987063388242016) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 1044926382142177288) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 10469457948) (lf 8781587032269226901566) (lf 5436219409)) (node (lf 132503030833297) (lf 100062672142390) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 1130494775867523092) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797))) (node (node (lf 729121) (lf 7896026211044618059816) (lf 729121) (lf 729121)) (node (lf 11584834534455803985946) (lf 1008922871206674490) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709958095064) (lf 1130512369261789222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457393) (lf 7305793440084505690132) (lf 3457393) (lf 3457393))) (node (node (lf 55528357437477) (lf 864791195556429868) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 117661435084876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192074417) (lf 6493884492663606050824) (lf 132507192074417) (lf 132507192074417)) (node (lf 105565197000756) (lf 765696601867157530) (lf 105565197000756) (lf 105565197000756))))) (node (node (node (node (lf 548883) (lf 100064618643510) (lf 1071946878649925664) (lf 548883)) (node (lf 88859811120685952352403462) (lf 12886310956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1008922871475208276) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 5682272789415183171592) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 7527028272577902870556) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 105565196697652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080978823360118928) (lf 138002668888144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195149) (lf 8781505937789120135176) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 954848889755303964) (lf 8191291226307494019142) (lf 7748434236364146507923)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1130522263792844822) (lf 8120901717) (lf 8120901717)) (node (lf 3457353) (lf 7453250294686092181516) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 7822338313941447966760) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 136347495776314) (lf 12953567408) (lf 12953567408)) (node (lf 13208400238163494748198) (lf 1130512369932877872) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473789) (lf 936831191234117654) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597603) (lf 9328967738) (lf 891820483057057824) (lf 1597603)) (node (lf 26940786647049) (lf 954857686116761644) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 14362132566) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 774704904928591900) (lf 7453376411968333201450) (lf 647185)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 1130511267736879112) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 8191264170624869285896) (lf 3326235) (lf 3326235))) (node (node (lf 954862087049461892) (lf 9150666010240467468316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691307031) (lf 131953610063926) (lf 3691307031) (lf 3691307031)) (node (lf 14832804045) (lf 138004279803930) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 7010438369321756573716) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 11275124776) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1080981571198910550) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999)) (node (lf 85771235967004) (lf 6494019608349008805910) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 7453232293481722200100) (lf 13221601413)) (node (lf 1044928033423917192) (lf 1116987273641771052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 136354475212896) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 7453223270889304653832) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695919) (lf 7527091322972686172188) (lf 7674728344649111994430) (lf 1695919)) (node (lf 11216124826914795094032) (lf 98962892423220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 1130496974353940492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 270359) (lf 7822230227550390878248) (lf 270359) (lf 270359)) (node (lf 450601) (lf 117660629778490) (lf 450601) (lf 450601)) (node (lf 1843297) (lf 1130496975964553252) (lf 1843297) (lf 1843297)) (node (lf 3424615) (lf 891794094777696276) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 810742494819418156) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 136352327729252) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957436039342) (lf 138004280246352) (lf 131957436039342) (lf 131957436039342)) (node (lf 1116985075893731368) (lf 7674728322658879438870) (lf 1116985075893731368) (lf 1116985075893731368)))) (node (node (node (lf 92918464454789) (lf 131950724382820) (lf 1071984265669754916) (lf 92918464454789)) (node (lf 26941055131685) (lf 105565196337204) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 7449862207) (lf 7305676339897124077576) (lf 7449862207) (lf 7449862207))) (node (node (lf 11879456905) (lf 1080949679992553500) (lf 7674737355146901635140) (lf 11879456905)) (node (lf 132504104607889) (lf 954868686333313078) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 1130512368053829652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178809) (lf 1044917586317459468) (lf 3178809) (lf 3178809))) (node (node (lf 32437539397651) (lf 8855256902879259574312) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 14362001466) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 1130525563401519142) (lf 6913040483) (lf 6913040483)) (node (lf 3391859) (lf 7674737328758622568468) (lf 3391859) (lf 3391859))) (node (node (lf 88255274414891845003001860) (lf 819749696892747820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352519) (lf 1008918473428697164) (lf 5973352519) (lf 5973352519)) (node (lf 132507057660081) (lf 7674476113383164837896) (lf 132507057660081) (lf 132507057660081)) (node (lf 98962757812231) (lf 909811792090497050) (lf 98962757812231) (lf 98962757812231))))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1071950177184858144) (lf 1138821)) (node (lf 783718705347707014) (lf 105564659859500) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112163810721930) (lf 9150593983432754987092) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 6272568599774962565128) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 756690506016423964) (lf 1044949473899970598) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 5704687637) (lf 10469818396) (lf 1044957172628963398) (lf 5704687637)) (node (lf 3557072917) (lf 8855392018564662329398) (lf 3557072917) (lf 3557072917)) (node (lf 991321) (lf 137999044313114) (lf 991321) (lf 991321)) (node (lf 3293515) (lf 7231979437793722482700) (lf 3293515) (lf 3293515))) (node (node (lf 120956816408716) (lf 918826690074476584) (lf 120956816408716) (lf 120956816408716)) (node (lf 1581232) (lf 1117004870659801164) (lf 1581232) (lf 1581232)) (node (lf 16108036264) (lf 1130525564072607792) (lf 16108036264) (lf 16108036264)) (node (lf 3383707) (lf 1071939182068498454) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 131950724382778) (lf 909835981346619424) (lf 1409359877)) (node (lf 97318121824421) (lf 123156845821996) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132676) (lf 1008923971389489238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991351) (lf 882780298318970888) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 864790094971043868) (lf 1044946175633473578) (lf 1187975)) (node (lf 12819226795) (lf 8855401024664405458996) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 1130517864806744072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277089) (lf 8191291192222633558024) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 7527046293573482151976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 1008906379203444790) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 138000118136864) (lf 1826911) (lf 1826911)) (node (lf 3408225) (lf 8781325800401094754324) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 1008898682219397160) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1572966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 1130514570432561222) (lf 62129856929839) (lf 62129856929839)) (node (lf 810740300963545128) (lf 7010555464011580047382) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 73735) (lf 1117010364392734806) (lf 7453250307880231714852) (lf 73735)) (node (lf 32438747504683) (lf 819754092120686644) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 16643981412) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 1044925282630533128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214731789) (lf 8264961085922410414108) (lf 8781532989073698357310) (lf 2214731789)) (node (lf 106114751783081) (lf 1080962874132447284) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441748167) (lf 1130512367516958732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325))) (node (node (lf 729111) (lf 810740298614734888) (lf 729111) (lf 729111)) (node (lf 991285) (lf 12885737530) (lf 991285) (lf 991285)) (node (lf 53332287299617) (lf 1130514568150859812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3441003) (lf 7453232284685629177876) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 7896017206044386557996) (lf 15235063971) (lf 15235063971)) (node (lf 5839118407) (lf 131954281152618) (lf 5839118407) (lf 5839118407)) (node (lf 62129856716849) (lf 1130534363252768862) (lf 62129856716849) (lf 62129856716849)) (node (lf 105564659351559) (lf 7969885235038023893014) (lf 105564659351559) (lf 105564659351559)))) (node (node (node (lf 92368171745412) (lf 131950724382822) (lf 7453277330577507614758) (lf 92368171745412)) (node (lf 24741897609229) (lf 1008905279020417076) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 131948912394340) (lf 7584096337) (lf 7584096337)) (node (lf 210014103650366) (lf 8781415865796572561416) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1812111379) (lf 963875883843239964) (lf 1044946177378304068) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 105565330898998) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332287348821) (lf 1130488178931875862) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211583) (lf 7231817308207136849932) (lf 3211583) (lf 3211583))) (node (node (lf 10404224882845061103626) (lf 92365822312488) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 835642) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 855777395541000234) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375481) (lf 8781559987581718446100) (lf 3375481) (lf 3375481))) (node (node (lf 99517145063557) (lf 9150404810258172526636) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436383241) (lf 112157300392012) (lf 5436383241) (lf 5436383241)) (node (lf 1085498367919390896) (lf 6124985639985762959368) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1116991672963498036) (lf 7453250302382673575962) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 882809985133166624) (lf 1204359)) (node (lf 1384489) (lf 8265060173910305767468) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1117009263874310228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7453160220494521352200) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 6641602571436743295004) (lf 7453277332776530870314) (lf 112711552835717)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1130488177992351752) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283283) (lf 1008892085283848220) (lf 1071984268622544976) (lf 117110136283283)) (node (lf 134152566751380) (lf 963870382661222454) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930389) (lf 1130500273828397082) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342673) (lf 8781532961585907662860) (lf 3342673) (lf 3342673))) (node (node (lf 2214846491) (lf 8265096200508301541416) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 116561118281812) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 7231862349700968775702) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483134469) (lf 12886040676) (lf 972888576092618784) (lf 2483134469)) (node (lf 128104984289447) (lf 1008900881242652716) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854107422429315212) (lf 1080981565830103126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 972852292208558088) (lf 974951) (lf 974951))) (node (node (lf 1302667) (lf 98966515908636) (lf 7453340386469849055280) (lf 1302667)) (node (lf 16040583343) (lf 12080431156) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326245) (lf 1071984263790706696) (lf 3326245) (lf 3326245))) (node (node (lf 963857191810515078) (lf 774711501595705384) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1107989974220161190) (lf 1116992771199893558) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913153249393488019486) (lf 138001997414432) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375461) (lf 7231817312605183361044) (lf 3375461) (lf 3375461))) (node (node (lf 999903581552459926) (lf 92365822656552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6778691653) (lf 123158188032096) (lf 6778691653) (lf 6778691653)) (node (lf 61030076833871) (lf 138004280164422) (lf 61030076833871) (lf 61030076833871)) (node (lf 11275427880) (lf 7453340372176197894166) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 1122439) (lf 1106022) (lf 1044931881579446308) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7896026217641687826484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 16107044970) (lf 16040730831) (lf 16040730831)) (node (lf 136905574121688) (lf 7305658325498614562824) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3288473609) (lf 9150404801462079504412) (lf 1044946176975650878) (lf 3288473609)) (node (lf 97318390276241) (lf 105565330554934) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881943) (lf 1130534357749841932) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337))) (node (node (lf 5972860937) (lf 819747495050919976) (lf 5972860937) (lf 5972860937)) (node (lf 34638576050203) (lf 954875276826345530) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212121) (lf 1130496976098770982) (lf 123710025212121) (lf 123710025212121)) (node (lf 3285391) (lf 7969786154746709934100) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 810742497772208172) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 954875277900152908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723467824) (lf 5682227753418909384712) (lf 202317723467824) (lf 202317723467824)) (node (lf 1080958477897957420) (lf 1044949472826228758) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 221195) (lf 136348770959466) (lf 7453340380972290916390) (lf 221195)) (node (lf 11068316684945203691532) (lf 1080962874132086836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178595533) (lf 136347495776358) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227907) (lf 7674638242969750470664) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 105563586084892) (lf 8781587035567761784900) (lf 10134659219)) (node (lf 3557187619) (lf 1116998272918945846) (lf 3557187619) (lf 3557187619)) (node (lf 6510288983) (lf 1130494776001740822) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 765688905285763084) (lf 3350935) (lf 3350935))) (node (node (lf 85772310036618) (lf 963875884648546344) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732412989545260630046) (lf 123152416636986) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13134604253569890156580) (lf 1130514568553513002) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473785) (lf 7010456384819777716246) (lf 3473785) (lf 3473785))) (node (node (lf 810740302977712260) (lf 94564711350316) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1477229060987322376) (lf 9150666036628746534988) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 974947) (lf 7231790284410349322248) (lf 974947) (lf 974947)) (node (lf 105565331218486) (lf 7969903251635556663322) (lf 105565331218486) (lf 105565331218486)))))) (node (node (node (node (node (lf 548869) (lf 963870381587218443) (lf 882795691481792544) (lf 548869)) (node (lf 88858040197222780681601030) (lf 918839888643194924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 8191020976244990836744) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 6715371533333206204444) (lf 7305793449980110340134) (lf 1400971)) (node (lf 130304007577765) (lf 12886376500) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 138000521404464) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 7674701293364533772296) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 918820092602056732) (lf 8191264204709729747014) (lf 12013723795)) (node (lf 12148170899) (lf 918834386655871030) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 1130512368188047382) (lf 6510288981) (lf 6510288981)) (node (lf 3293511) (lf 7969732107153134878732) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 105564391424040) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935485086) (lf 131948912361530) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 1130534359763107882) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391869) (lf 882787994900365334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597579) (lf 1105978) (lf 999903577189629984) (lf 1597579)) (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1117009263874359380) (lf 130306155323595) (lf 130306155323595)) (node (lf 958565) (lf 8781325793804024987656) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 1044939578563608618) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 954862083894837300) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1130496974085505032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 8781541966586139164680) (lf 3195163) (lf 3195163))) (node (node (lf 810733704834072708) (lf 1080949679992897564) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405351) (lf 12214632502) (lf 3691405351) (lf 3691405351)) (node (lf 15101305045) (lf 1130517866014703642) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 1071984264059142156) (lf 3490133) (lf 3490133))) (node (node (lf 4228112411) (lf 963862686079828008) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 117660629893206) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 1130534361105285182) (lf 16175177901) (lf 16175177901)) (node (lf 10470121500) (lf 8191102048734865047574) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13221568645) (lf 1117004866834595916) (lf 130857453862944) (lf 13221568645)) (node (lf 128104984289417) (lf 1116987273641754668) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 15033221216) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 9150395794262824747036) (lf 1044953872617635888) (lf 1695879)) (node (lf 11216124826914795126824) (lf 1008905279423381556) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 65427317907527) (lf 137998104789004) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863))) (node (node (lf 1543675913) (lf 810740295796162600) (lf 1543675913) (lf 1543675913)) (node (lf 3691421737) (lf 9150666024534118629430) (lf 3691421737) (lf 3691421737)) (node (lf 123160269275294) (lf 16846225440) (lf 123160269275294) (lf 123160269275294)) (node (lf 3539301) (lf 765693303332274196) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 1116985074618548264) (lf 1335331) (lf 1335331)) (node (lf 116561924366530) (lf 12885737572) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108085454) (lf 138004280197194) (lf 16108085454) (lf 16108085454)) (node (lf 92368305733672) (lf 8781505945485701529622) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 2751537157) (lf 123154631311456) (lf 1044943976207532068) (lf 2751537157)) (node (lf 94569476931722) (lf 819754095341912116) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1117015860944076896) (lf 16040714439) (lf 16040714439)) (node (lf 137455329968348) (lf 8781397851398063046664) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 9731940489) (lf 1008892084880883740) (lf 8191327250706466537534) (lf 9731940489)) (node (lf 106114751733905) (lf 1080963973643714614) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211661586583) (lf 1130496974890811412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424565) (lf 7453160222693544607756) (lf 3424565) (lf 3424565))) (node (node (lf 729097) (lf 100066832859176) (lf 729097) (lf 729097)) (node (lf 11584825526706189451290) (lf 116554944118842) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709958095056) (lf 1130514568285077542) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 7453367392674450538516) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 7822239236948668891180) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436399685) (lf 8265105227498765598796) (lf 5436399685) (lf 5436399685)) (node (lf 132507191877809) (lf 7231754255613330292744) (lf 132507191877809) (lf 132507191877809)) (node (lf 918833285130780679) (lf 855768595756744730) (lf 918833285130780679) (lf 918833285130780679))))) (node (node (node (node (lf 548899) (lf 100064887078966) (lf 909818389160312864) (lf 548899)) (node (lf 100616656707747) (lf 1008911881190768684) (lf 100616656707747) (lf 100616656707747)) (node (lf 927853687049044106) (lf 1008922871609426004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 675614713043927048) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 7822176177757792567324) (lf 7969903258232626429990) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 105565196730420) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670224) (lf 138004682154094) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 8855392004271011168284) (lf 1044949476047454278) (lf 1220629)) (node (lf 3557187621) (lf 8265096208204882935862) (lf 3557187621) (lf 3557187621)) (node (lf 8120967257) (lf 1130525562327777302) (lf 8120967257) (lf 8120967257)) (node (lf 3490121) (lf 7969759128750899150860) (lf 3490121) (lf 3490121))) (node (node (lf 121506572181645) (lf 7896125290236420390952) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953567408) (lf 1117024657037197370) (lf 12953567408) (lf 12953567408)) (node (lf 136905372803241) (lf 1130514568956166192) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506557) (lf 972859988789952534) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 7114014727) (lf 936856480001851424) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 8855392013067104190508) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 14362165334) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 738665108095631368) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 9150359765465805717532) (lf 1044943976610185258) (lf 385055)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 1130512367248523272) (lf 121510599237829) (lf 121510599237829)) (node (lf 3490077) (lf 1044946173351772168) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248516) (lf 6715389554328785485864) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7986405399) (lf 136351656640566) (lf 7986405399) (lf 7986405399)) (node (lf 14832803997) (lf 1130534358689366042) (lf 14832803997) (lf 14832803997)) (node (lf 3490135) (lf 7674521155976508391444) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 11275157544) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1117010368217940054) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929895) (lf 1130522266879852612) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080949681804935196) (lf 7010528442413815775254) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 11074183301) (lf 14362402902) (lf 7674593222366639472676) (lf 11074183301)) (node (lf 1044931881915957384) (lf 1080958476085968940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731147) (lf 835684) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7674584199774221926408) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 7822239228152575868956) (lf 7969876249829001691198) (lf 7600842271574581133446)) (node (lf 97318524526761) (lf 1080962874132430900) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511405016791359471638) (lf 1130500272888872972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 5972959255) (lf 7896017203845363302440) (lf 5972959255) (lf 5972959255)) (node (lf 8120623145) (lf 1572922) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018385) (lf 1130500274499485732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457383) (lf 909808493555613716) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 864790096044785708) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 12885770342) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957436039342) (lf 1130534362313244752) (lf 131957436039342) (lf 131957436039342)) (node (lf 810742500255236140) (lf 7969876227838769135638) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 756683911430455428) (lf 136348502524004) (lf 7010528451209908797478) (lf 756683911430455428)) (node (lf 33538393350187) (lf 954862082686664756) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223437) (lf 7114375268) (lf 6510223437) (lf 6510223437)) (node (lf 210014640652382) (lf 7453250292487068925960) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14026940553) (lf 1116978477548388380) (lf 7969885260326791331908) (lf 14026940553)) (node (lf 7084346957107568115856) (lf 963875885588070454) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076770979996205891734) (lf 1130514567077117972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227961) (lf 6051225687487578062860) (lf 3227961) (lf 3227961))) (node (node (lf 85231410240267290920763402) (lf 9150404808059149271080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 117654455763002) (lf 4094074925) (lf 4094074925)) (node (lf 7181475939) (lf 138004279902246) (lf 7181475939) (lf 7181475939)) (node (lf 3473779) (lf 7969885233938512265236) (lf 3473779) (lf 3473779))) (node (node (lf 99517145063587) (lf 819749697026965548) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 1008918473831350348) (lf 5436399625) (lf 5436399625)) (node (lf 132506789224625) (lf 5534689829625983565832) (lf 132506789224625) (lf 132506789224625)) (node (lf 98962757812235) (lf 7453223280784909303834) (lf 98962757812235) (lf 98962757812235))))) (node (node (node (node (lf 1204357) (lf 1080963975187660854) (lf 855780690384781344) (lf 1204357)) (node (lf 819747502366670982) (lf 1080969475228827692) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 113263322349706) (lf 116555078467668) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 7010438362724686807048) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 756690506419077148) (lf 1044953871946547238) (lf 112710479126669)) (node (lf 3288719403) (lf 7896125296833490157620) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 675614718748180488) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 10469851164) (lf 1071984267951456326) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 9150539923744552026166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 1130493676758532122) (lf 123709622509781) (lf 123709622509781)) (node (lf 3342667) (lf 7453340366678639755276) (lf 3342667) (lf 3342667))) (node (node (lf 990878240020267148) (lf 8855355982071061905448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 14228652116) (lf 1597507) (lf 1597507)) (node (lf 16644907176) (lf 1130534360165761072) (lf 16644907176) (lf 16644907176)) (node (lf 3408255) (lf 6125057705276382412822) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 136348770959418) (lf 936857579513495584) (lf 2483101701)) (node (lf 92919941079177) (lf 11543560236) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 9150593984532266614870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 891787497707929608) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 7527082315773431414812) (lf 1044953872214982698) (lf 1302673)) (node (lf 16040452267) (lf 9150548929844295155764) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1130522262853320712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178789) (lf 1044949471886704648) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 7822194198753371848744) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 100062404050998) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 138000520839200) (lf 6510338135) (lf 6510338135)) (node (lf 3440993) (lf 6051225691885624573972) (lf 3440993) (lf 3440993))) (node (node (lf 12819095703) (lf 1008898682353614888) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1572970) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 1130517868967493702) (lf 7584211047) (lf 7584211047)) (node (lf 819747500218302504) (lf 7453277321781414592534) (lf 819747500218302504) (lf 819747500218302504)))) (node (node (node (lf 188423) (lf 1117010364661170262) (lf 7969759141945038684196) (lf 188423)) (node (lf 58827831877675) (lf 864791196093300788) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 868454) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437736) (lf 6272640657369000624136) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3288473613) (lf 819740900799725596) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 132503030849705) (lf 1116991671688282164) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 1130514566540247052) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522861) (lf 7969660049559096819724) (lf 3522861) (lf 3522861))) (node (node (lf 2214764553) (lf 810740298748952616) (lf 2214764553) (lf 2214764553)) (node (lf 991273) (lf 12885770298) (lf 991273) (lf 991273)) (node (lf 1585320401457315920) (lf 1130517866685792292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457387) (lf 7453250299084138692628) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 136352327729258) (lf 6912925767) (lf 6912925767)) (node (lf 202317723713616) (lf 138004683096174) (lf 202317723713616) (lf 202317723713616)) (node (lf 11543863340) (lf 1044943975268007958) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 92368641532038) (lf 136348502524006) (lf 1044931881713664038) (lf 92368641532038)) (node (lf 33538393350181) (lf 98962757861428) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223377) (lf 136347495776356) (lf 6510223377) (lf 6510223377)) (node (lf 3187075) (lf 7231916385199915925512) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 12886179868) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 1466419) (lf 105565330915382) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 134700240994326) (lf 5973401685) (lf 5973401685)) (node (lf 3244351) (lf 7305604284502109274124) (lf 3244351) (lf 3244351))) (node (node (lf 87421711769747) (lf 92366090747944) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 868410) (lf 4228341815) (lf 4228341815)) (node (lf 1603345245797105732) (lf 1130507971483648042) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408249) (lf 8191327227616722354196) (lf 3408249) (lf 3408249))) (node (node (lf 99517413499013) (lf 105564659466284) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973254153) (lf 1117004865827799116) (lf 5973254153) (lf 5973254153)) (node (lf 1085498367650955440) (lf 6272559592575707807752) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 100064886734902) (lf 7453277323980437848090) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 1335431) (lf 1116992771199516683) (lf 891817184522125344) (lf 1335431)) (node (lf 26940786663461) (lf 918828888695078956) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 116555346919508) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 6715389547731715719196) (lf 7969786166841337839658) (lf 112711552966797)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 134699301470216) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 1008892085552283676) (lf 1071984269159415896) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 963870382929657910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687700) (lf 1130507970409906202) (lf 123159866687700) (lf 123159866687700)) (node (lf 3375445) (lf 7453376395475658784780) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 954855486690852904) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 116561118314580) (lf 5570650179) (lf 5570650179)) (node (lf 58830516477995) (lf 1130517868430622782) (lf 58830516477995) (lf 58830516477995)) (node (lf 9328607239) (lf 6272640665065582018582) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 4630618117) (lf 136352327884920) (lf 999910174259494944) (lf 4630618117)) (node (lf 128104447402121) (lf 1008900881645305900) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 1117010363385938006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974935) (lf 999873890375434248) (lf 974935) (lf 974935))) (node (node (lf 1433739) (lf 810733701544968220) (lf 7305793455477668479024) (lf 1433739)) (node (lf 1450033) (lf 12080463924) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1103463281961631756) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 963870385950048390) (lf 774711501729923112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107989974220161174) (lf 100062672502838) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025162959) (lf 138002265882656) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391845) (lf 7305604288900155785236) (lf 3391845) (lf 3391845))) (node (node (lf 2214830097) (lf 92366091092008) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 123158188048480) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960527) (lf 1130534361642156102) (lf 7449960527) (lf 7449960527)) (node (lf 92368305684520) (lf 7674701301061115166742) (lf 92368305684520) (lf 92368305684520)))) (node (node (node (lf 1237127) (lf 1138790) (lf 7231979450987862016036) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 100067638165556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 16643981418) (lf 13893198023) (lf 13893198023)) (node (lf 25502318652) (lf 7453232278088559411208) (lf 25502318652) (lf 25502318652))) (node (node (lf 5435957257) (lf 105563585724444) (lf 7969930293024530235454) (lf 5435957257)) (node (lf 132503030833321) (lf 954863182198292534) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 1130485979774369812) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260721) (lf 6051207673089068548108) (lf 3260721) (lf 3260721))) (node (node (lf 729109) (lf 864791195287994408) (lf 729109) (lf 729109)) (node (lf 32439015923739) (lf 13690830906) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 1130500274633703462) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375473) (lf 7231979442191768993812) (lf 3375473) (lf 3375473))) (node (node (lf 15235113123) (lf 8855247897879028072492) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 954875278302806092) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192107241) (lf 630578716770140168) (lf 132507192107241) (lf 132507192107241)) (node (lf 1116987274648551468) (lf 1044953870872805398) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 352267) (lf 1117024658043895920) (lf 7969849215037097885734) (lf 352267)) (node (lf 97318390292645) (lf 1116991671687921716) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 1117024657037197414) (lf 132506252353743) (lf 132506252353743)) (node (lf 3252619) (lf 1044931879700398088) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 105563586117660) (lf 1044953873959813188) (lf 10403094675)) (node (lf 3959873587) (lf 7822338321638029361206) (lf 3959873587) (lf 3959873587)) (node (lf 729175) (lf 1130496975025029142) (lf 729175) (lf 729175)) (node (lf 3547567) (lf 855760899175350284) (lf 3547567) (lf 3547567))) (node (node (lf 86871821664394) (lf 12886278184) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691372719) (lf 7114358842) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603345245796859940) (lf 1130517867088445482) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3506553) (lf 7453178242589612261398) (lf 3506553) (lf 3506553))) (node (node (lf 810742502000967812) (lf 94564845568044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061658427400) (lf 8265105231896812109908) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 974931) (lf 7305577260705321746440) (lf 974931) (lf 974931)) (node (lf 918834388870463542) (lf 8191264180520473935898) (lf 918834388870463542) (lf 918834388870463542)))))) (node (node (node (node (node (lf 286727) (lf 12214951990) (lf 909817289648668704) (lf 286727)) (node (lf 88859811084653856798556166) (lf 954868685662224428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094859710474) (lf 14227947604) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13651122103079349665842) (lf 1044916486537379848) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1663115) (lf 756690503197851676) (lf 7674728331454972461094) (lf 1663115)) (node (lf 130304007577741) (lf 1008911881727639604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670284) (lf 138001460928574) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3383707) (lf 7969849198544423469064) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 918820093004709916) (lf 1044946177512521798) (lf 14161207443)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1130514567211335702) (lf 8120901717) (lf 8120901717)) (node (lf 3408201) (lf 7453232280287582666764) (lf 3408201) (lf 3408201))) (node (node (lf 18143888187405) (lf 1080969474960392232) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 136347495743546) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 1130507971886301232) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3416479) (lf 891795194289324054) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 1138746) (lf 127556100014112) (lf 1335443)) (node (lf 2751782921) (lf 954857685714108460) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 958549) (lf 693629111553441800) (lf 958549) (lf 958549))) (node (node (lf 7527046286980775231620) (lf 8264916049926136627228) (lf 8781505956480817807402) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8855392017465150701620) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 1130500272620437512) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277083) (lf 7674755336560062316552) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 85769021341724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309031) (lf 12214648886) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 1130522264061280282) (lf 15101305037) (lf 15101305037)) (node (lf 3359063) (lf 5682272796012252938260) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 9150548923247225389096) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 117660629909590) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 1130512371275055172) (lf 15906480301) (lf 15906480301)) (node (lf 85770967482396) (lf 1044926383081701398) (lf 85770967482396) (lf 85770967482396)))) (node (node (node (lf 10000375941) (lf 116557561495636) (lf 6494001601647080685604) (lf 10000375941)) (node (lf 792726454291169416) (lf 94565114363948) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 15033253984) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 7231862342004387381256) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 819740897981153308) (lf 7305793463174249873470) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 8855446060660679245876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1130493675819008012) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522857) (lf 6272559594774731063308) (lf 3522857) (lf 3522857))) (node (node (lf 188437) (lf 864790095776350248) (lf 188437) (lf 188437)) (node (lf 450613) (lf 112163071557690) (lf 450613) (lf 450613)) (node (lf 1008928926440472734) (lf 138004682096672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359079) (lf 855765297221861396) (lf 3359079) (lf 3359079))) (node (node (lf 2617548835) (lf 9150666016837537234984) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 12885770340) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085422) (lf 1130534361910591562) (lf 16108085422) (lf 16108085422)) (node (lf 1080956278874701864) (lf 7305793441184017317910) (lf 1080956278874701864) (lf 1080956278874701864)))) (node (node (node (lf 139273) (lf 9328967780) (lf 7969930278730879074340) (lf 139273)) (node (lf 95668988559498) (lf 8855256909476329340980) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 123152416686176) (lf 16040845519) (lf 16040845519)) (node (lf 7986864223) (lf 6494019600652427411464) (lf 7986864223) (lf 7986864223))) (node (node (lf 11879456909) (lf 85768752545820) (lf 1044953873557159998) (lf 11879456909)) (node (lf 132504104607913) (lf 1116992771199549494) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 1130500273425743892) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473717) (lf 7674521151578461880332) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 819747497869492264) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1080980466318344250) (lf 4094124085) (lf 4094124085)) (node (lf 123709958062288) (lf 1130517866820010022) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506545) (lf 7674728321559367811092) (lf 3506545) (lf 3506545))) (node (node (lf 55528894341157) (lf 7896026213243641315372) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270597) (lf 9150548943038434689100) (lf 5973270597) (lf 5973270597)) (node (lf 132507057856721) (lf 7305541231908302716936) (lf 132507057856721) (lf 132507057856721)) (node (lf 918833285130780683) (lf 882790193923620890) (lf 918833285130780683) (lf 918833285130780683))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064887095350) (lf 127554489204768) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 105564659810348) (lf 100617059377319) (lf 100617059377319)) (node (lf 927853687049044106) (lf 1008922871877861460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 6051207670890045292552) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 92369446043676) (lf 8191264187117543702566) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 1080969475765698612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653840) (lf 1130480481410842632) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 3557007381) (lf 9150539909450900865052) (lf 8191327255104513048646) (lf 3557007381)) (node (lf 4094074917) (lf 954863183272247350) (lf 4094074917) (lf 4094074917)) (node (lf 794713) (lf 138004279771158) (lf 794713) (lf 794713)) (node (lf 3195211) (lf 7453277316283856453644) (lf 3195211) (lf 3195211))) (node (node (lf 86321998758028) (lf 8265060171711282511912) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581246) (lf 954875284074168396) (lf 1581246) (lf 1581246)) (node (lf 16644964585) (lf 1130517867491098672) (lf 16644964585) (lf 16644964585)) (node (lf 3539325) (lf 999881586956828694) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1089541) (lf 7114014731) (lf 127556502716448) (lf 1089541)) (node (lf 3288670217) (lf 9150539918246993887276) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323533) (lf 131955757547606) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007221) (lf 747672307484590088) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 6715425576528734748700) (lf 7969903260431649685546) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 963869283015376948) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 1103492968507588616) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178785) (lf 8781559980984648679432) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 774711498777133096) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1008906378800791606) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 137999715434528) (lf 14832738461) (lf 14832738461)) (node (lf 3277151) (lf 7969669061156398088212) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 15033958496) (lf 14161633475) (lf 14161633475)) (node (lf 7584211051) (lf 1130525565414785092) (lf 7584211051) (lf 7584211051)) (node (lf 1116978478555529244) (lf 7453250300183650320406) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 13221666949) (lf 117657073123414) (lf 8191102056431446442020) (lf 13221666949)) (node (lf 1044931881915941000) (lf 1116987273641803820) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989319) (lf 868452) (lf 6375989319) (lf 6375989319)) (node (lf 8121147481) (lf 7969732104954111623176) (lf 8121147481) (lf 8121147481))) (node (node (lf 1187857) (lf 7896026204447548293148) (lf 8191237178713918963774) (lf 1187857)) (node (lf 106114751783085) (lf 1116991671688265780) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 1130507969470382092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260715) (lf 7305577262904345001996) (lf 3260715) (lf 3260715))) (node (node (lf 188425) (lf 98967321215016) (lf 188425) (lf 188425)) (node (lf 991287) (lf 123158187999290) (lf 991287) (lf 991287)) (node (lf 53332690018337) (lf 1130507971080994852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359083) (lf 999880487445200916) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 131954281152614) (lf 1630279) (lf 1630279)) (node (lf 16040706222) (lf 1130525566756962392) (lf 16040706222) (lf 16040706222)) (node (lf 819749699241558060) (lf 1044942875756363798) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 79174032212100) (lf 136348770959460) (lf 7453250308979743342630) (lf 79174032212100)) (node (lf 26941055131661) (lf 963869282075623476) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 131948912361572) (lf 7583965261) (lf 7583965261)) (node (lf 210014640652350) (lf 7674611221371986198536) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14027202705) (lf 918839887569453084) (lf 8191246189211708604484) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 12886392886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 1130517865612050452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277113) (lf 6272586616372495335436) (lf 3277113) (lf 3277113))) (node (node (lf 10404098780955983101962) (lf 105564391030824) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4094074909) (lf 15033172026) (lf 4094074909) (lf 4094074909)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (node (lf 3506547) (lf 1044943975133790228) (lf 3506547) (lf 3506547))) (node (node (lf 99517413499043) (lf 819749697295401004) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270537) (lf 9150593979034708475980) (lf 5973270537) (lf 5973270537)) (node (lf 1085498367919587536) (lf 5682263782215928414216) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 98965375451188) (lf 7453232287984164061210) (lf 98965375451188) (lf 98965375451188))))) (node (node (node (node (lf 1335429) (lf 1080963975456096310) (lf 909823886718533664) (lf 1335429)) (node (lf 819750800968704134) (lf 1116998272247857196) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1679437) (lf 116555346903124) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 8855193845887406506012) (lf 1044957170481479718) (lf 112711552868493)) (node (lf 3288719399) (lf 918833286741590068) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103464381204840456) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 1044942874816839688) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 136349911810076) (lf 8191291228506517274698) (lf 99516339626131)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1130494776270176282) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391821) (lf 8781505939988143390732) (lf 3391821) (lf 3391821))) (node (node (lf 120956816359564) (lf 9150503887250951602216) (lf 120956816359564) (lf 120956816359564)) (node (lf 4765294659) (lf 1008922877649223764) (lf 4765294659) (lf 4765294659)) (node (lf 136355549880488) (lf 1130511271360757822) (lf 136355549880488) (lf 136355549880488)) (node (lf 3441023) (lf 6272631657866327261206) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 1572999) (lf 127556636950560) (lf 4630585349)) (node (lf 128104447402149) (lf 11543593004) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 117654590095446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 909801896485847048) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 7822230220953321111580) (lf 1071984266072408106) (lf 1433745)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1130525561388253192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227941) (lf 8191327221019652587528) (lf 3227941) (lf 3227941))) (node (node (lf 118209782210711) (lf 94569274638376) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 100062672486454) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338127) (lf 138001460477984) (lf 6510338127) (lf 6510338127)) (node (lf 3490145) (lf 6272586620770541846548) (lf 3490145) (lf 3490145))) (node (node (lf 14966579351) (lf 8855446054063609479208) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 16107700336) (lf 5704884293) (lf 5704884293)) (node (lf 62129856897103) (lf 1130522267014070342) (lf 62129856897103) (lf 62129856897103)) (node (lf 819747500486737960) (lf 7969786155846221561878) (lf 819747500486737960) (lf 819747500486737960)))) (node (node (node (lf 319495) (lf 15033491552) (lf 7453277329477995986980) (lf 319495)) (node (lf 58827831894059) (lf 7527091336166825705524) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 16107044966) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437720) (lf 6494001586253917896712) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 819740900933943324) (lf 1044943977952362558) (lf 5435957261)) (node (lf 132504104607919) (lf 1080962874132480052) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881991) (lf 1130517865075179532) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801))) (node (node (lf 270357) (lf 8855247895680004816936) (lf 270357) (lf 270357)) (node (lf 1405189058061565992) (lf 131954281152570) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1585320401457315872) (lf 1130525563267301412) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211631) (lf 7969759133148945661972) (lf 3211631) (lf 3211631))) (node (node (lf 12013854883) (lf 8264952087519248678956) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1117024661869101168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 5460866824533992112136) (lf 202317723713584) (lf 202317723713584)) (node (lf 94567328940076) (lf 7674755344256643710998) (lf 94567328940076) (lf 94567328940076)))) (node (node (node (lf 92368641532036) (lf 131950724382826) (lf 7231979452087373643814) (lf 92368641532036)) (node (lf 26941055082509) (lf 98962892079156) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 1117024657037197412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195139) (lf 7305703361494888349704) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 1008911880117026844) (lf 8191291225207982391364) (lf 3422773267)) (node (lf 3691421747) (lf 105565330948150) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 137998775877654) (lf 5973401685) (lf 5973401685)) (node (lf 3277119) (lf 7453178237092054122508) (lf 3277119) (lf 3277119))) (node (node (lf 711654513434574986) (lf 1116985074618155048) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341807) (lf 16107044922) (lf 4228341807) (lf 4228341807)) (node (lf 1603345245797105700) (lf 1130511270018580522) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424633) (lf 1071984264596013076) (lf 3424633) (lf 3424633))) (node (node (lf 810742502202319010) (lf 11543199788) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352457) (lf 1117004865827815500) (lf 5973352457) (lf 5973352457)) (node (lf 1085497268139327664) (lf 6493920521460625080328) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 105565330522119) (lf 7231979445490303877146) (lf 105565330522119) (lf 105565330522119))))) (node (node (node (node (lf 1597575) (lf 1116992772475125814) (lf 909831583300042784) (lf 1597575)) (node (lf 2751782949) (lf 918828889097732140) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1080980466318491732) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 774704901707366428) (lf 7231979454286396899370) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 137997836353544) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227927) (lf 7969885227341442498568) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 8855446047466539712540) (lf 1071984269562069086) (lf 117108525670533)) (node (lf 134152566636692) (lf 8855401025763917086774) (lf 134152566636692) (lf 134152566636692)) (node (lf 136354006221012) (lf 1130511268944838682) (lf 136354006221012) (lf 136354006221012)) (node (lf 3391829) (lf 7674755338759085572108) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 9150539916047970631720) (lf 4228128799) (lf 4228128799)) (node (lf 6644392003) (lf 1080980471687282772) (lf 6644392003) (lf 6644392003)) (node (lf 1630363545429098570) (lf 1130522266477199422) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810733704162213916) (lf 7010510428015306260502) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9463472261) (lf 13691347020) (lf 127557308121120) (lf 9463472261)) (node (lf 97318121808009) (lf 94564845912108) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 117654858547286) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 127552475889672) (lf 974903) (lf 974903))) (node (node (lf 1695883) (lf 810733701679185948) (lf 7674728336952530599984) (lf 1695883)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 1130484879725854732) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559))) (node (node (lf 963870386419851398) (lf 774711501998358568) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1107986125593821334) (lf 1080963973644075062) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162911) (lf 138002668584992) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424613) (lf 7453178241490100633620) (lf 3424613) (lf 3424613))) (node (node (lf 6509830173) (lf 1116985074618499112) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943859833552900) (lf 123158188081248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960495) (lf 1130517869235929162) (lf 7449960495) (lf 7449960495)) (node (lf 92365822165003) (lf 7969849206241004863510) (lf 92365822165003) (lf 92365822165003)))) (node (node (node (lf 1368199) (lf 868359) (lf 8781505953182282924068) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8264961099116549947444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 123152148234336) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 7674593206973476683784) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 918820090991296540) (lf 8191291221909447508030) (lf 3288604689)) (node (lf 106114751766673) (lf 12214288438) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 1130488178797658132) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309873) (lf 6272568601973985820684) (lf 3309873) (lf 3309873))) (node (node (lf 270345) (lf 7527091329569755938856) (lf 270345) (lf 270345)) (node (lf 11584834534455804051498) (lf 1008918473160097850) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709890961617) (lf 1130507971215212582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408241) (lf 7674701299961603538964) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 117661100425350) (lf 8855392030659290234956) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192107185) (lf 6051162634893771505672) (lf 132507192107185) (lf 132507192107185)) (node (lf 1116987274916986924) (lf 1071984264730230806) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 614411) (lf 1117024658312331376) (lf 8191210143922015158310) (lf 614411)) (node (lf 97318390292621) (lf 918839889180065844) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 1117024657037197418) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 7231979435594699227144) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1080969474155085852) (lf 8781650085962545086532) (lf 12013707411)) (node (lf 3959840803) (lf 7896125297933001785398) (lf 3959840803) (lf 3959840803)) (node (lf 8120901719) (lf 1130500273559961622) (lf 8120901719) (lf 8120901719)) (node (lf 3342661) (lf 882782497342226444) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 1008911880922333224) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 131948912345146) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808365639) (lf 1130522265135022122) (lf 61029808365639) (lf 61029808365639)) (node (lf 3187075) (lf 738672804677025814) (lf 3187075) (lf 3187075))) (node (node (lf 810742502202318980) (lf 94565114003500) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1477229061658411016) (lf 963886875201421396) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 974899) (lf 7453151213295266594824) (lf 974899) (lf 974899)) (node (lf 954863185621057590) (lf 1044953871141240858) (lf 954863185621057590) (lf 954863185621057590)))))))
set_option maxRecDepth 524288 in
private def p34855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d467e8d050d9245bc12d859b1a0d488e03d807d1a31484e15b9213235d48862dc89daa43f346c0d18cfea43333fc0a38ce6a427017c05a81b5243e486410d91ff2425487e67c814b1a5d48660da92191a6a48760a58cfea4330cb415b808123e248740e481990192197c145826b24320e4c90f52198102037c07192191a7e479c69e521f854201f490f86d70cea1a4c364825b0fa616f4057521f85420b0a90ec1b519fa052c699521b8eb61a9a90cc59b146d484e114822d194d480e05a91aea3d709542dc8972a3c324fc2dc893c8d470e4c1c0432d8cbe47ac351808123c207fc15b832d051647c60ea8266865b07fc15b91eb06e60af490191f107020e2416c82e1036a34444b289af065a46cc33751f1a3e207fa901d1e103fe017c6ac86a32406086c11691ff197507fe8f08d591ade087c0ff9212a42b45a41615213a3c235646b781c700ae1a8c040920323d6484c6ca82ad04fe361403e829d242a48641c48321040a1b043b891f90d2e033421f80aea43347ac351827f1b0a0a7403e8057037206d46e98d11239202bc34b867d0d820cac8eb5215a3d61a8c9098d951a8e480c06c80e11976373402d803f242a06d41c18381242f0b640385215855a0e1416c913aa42747846b786a3010247ac134865f057a0a2c1598267004e47dc696807b242647d406f8d46a4270acc351808104ce0074901843f239203340dc8dd2a3eb0a5c02b91d2a3c347d40da91e0a3eb47d46a3520b846a01c28fad20b01860adc6b791f5242632ea8fad20b056e35bc06191f50d4647ac1418d95044a0a046c281cb00ae037c14a82692421484e35191eb050236140e580570506365406f82950092480c134806d043647ec908c321241f0b0c8b48204a41b1dfc35e520b8d4647ac14191aea413016c03646a3a3d6197c351808524111a8e8f5865f0d46482614791eb240e351c0ab815f19e232ec0269144a3b71e0435246a399b647ac9038d4701a6476c156807904d209f41338d59002e009c0ea803b1ade47dc6968183011a1a2433a86a324120e140da8d1101ea05ba904d1f71ab247ac90386190c160b6418c821f19b6351c3308d2d0326060c4418313024a33c2903c65f051a0a4404282b3240b073c1335203a3d602d405b838505be0e4a900c0af0d4a47be3c08694a3d7351c8f581b523dd47ae8ee8d8523f6478419a8d6f053a072c02b83211a8e476c8fc807d02ae058c0af8cf11ba232ec02080fb0276136c6e991c9236247ac03680af043647968f2869aa3d7351c8fc80d301b247aa8ffc03f00e147f60418178a39b47340c1808119b547ee1c08389055a0e4a8fcc6190c1e017402f833f238947de0d891a8a3eb05540a48cf11a2247ce07d8138a3e3351c19a91ef829634428f6c7930ed1477604291dca3d7336c65d91e9807e01ba8f3c427082145660439158a3cb08148f1c67f0d891d463c38750a3c334440a58d46a3bf1b14057867f0d354776159826283ff476c6a341f783ee005c0ff51db8332066c0ce8d2d1a22476604191d4a3af072c10251d5820605f28e9c2c323a302bc36b877f0d25473e1208392a39b05fc0c0818319e2336c8e5c047013d4726227844b238f36f48b78dc6a38b03040618388a38702d405b8388a383017c8dfc2b7237b073410851bb80b601ca8dcc60f0c1619528dbc4b1025546d602f82b7039a084a8d9c7990ec7175c342c6850ec546c605b80eb235f0e4c1c251ad808a01c2894c6330cde44a432851ab81ca01c28d4c08302f90e0e30c860f067d0e061c180c70701469e15d85cf01920e128d2c45b0b9d195e29584b483b318b428b865683af075c0ec8620a34718b433251a185ce0e4a8cfc1bf0aad467631a8650a33718cc33851998ca2188c34187748dc71e1c37151918c5e4642343c687232f1e0c32e51958f0a15528c9c64107aa13228c8c3010635463e3249182a31b155c3c2c7330d071a0c3c2865ca317074401651898aae189c24887350e4212828c3c04903f1461631584930a2e048425b51838c56195a390c7790e41460638e87278f261c9a372c7790dc945fe17582d7019945f601380290ae145ee2978095032545e632284fb0262132a8bbc66d0baa123e3c887930eb9121e24380b9091d45d631384f50922127a271c01500520f1a085c4e709c6042a8b9c05b048601ca8b8c31701fe04928b7c08708ba0ea420a516d8c5e0c628b5c2c722d31af48b3c77f0dad45961f58ea2a2c701841ee5161817e0314016515f8c4a15f48aec65d0e7e1de43c441d183a2074c310515b80c211741ed515988be10528abc5a30b4e290a8aac5ef0bee0abc23380cca2a7149c21c51518c22186c275514f80b601ba8a6c0fb024d452e293843ca293169c332465b8c56196a8a3c4590919451602d80eb047e01c28a1c05b048601c28a0c2af0b9944fe22c848d016a1512206c087074610322a1c45700c20e841ee45418a8603242a0513d88ae123289dc05b01da01c289cc05b084703b4037440d88461154206513788ae0f6a89ac52f0cc944ce3c98782a2630ad4131512f8eea1cf63c3873c8da709e432e86d30eca1e2a896c5a72257149c33251298ee6449e3c98790a24b0dc450a45b3892a125c01645b18b6216cc057512383aa0ac410c512189f211b489046518c4619425f7c46f08e62fba890c3d507f1) (ReplayFast.packedGroup 6 0x188c9358a3704b60a2c0f886cb157a19e41a486bf040949ae1359269a2ba15da3c4c7890cb9499e25a8c06a4a706d48ec922302d20cb41c1829b0436001c6ad8d1900ae16146bc916f0dbe494c6bd8d81089a069c05786930cea1b5c930c5b5059548ae07485c38092027a0b4c1b523b20cb41c1829b0436001c0b4916f0dbe170c9018d5b1b0234646bd845300fe494c02b81b50dbe36040d3922b23a5494e02e80cf01b6035465291e9199548ae0da86df1b02069c03f805723b209a491580af019e036c06a8ca51996493e92e82c0a45709a403f80570d2a1a5c33c867d0d4a1c3c3608209040e0c84004800d23860e240b78403017a05fc20b808b014a332a901c0850566098c927920722d7017401f92589b5301f402b81cb23aa096c35f8c798f021b2a2e1c32d000e0e0c0b481b50b851d6603e81b50dbe45bc8ec805d1a4635946e181a708a647d406780db01aa32c48f48cd48eaf48ac36045c38436494c03e86df22de476414d8d231aca370c02b91d508a6069c360867d0d2e02bc07185c31b7d1b7e231923e8b8745bc8ec8d230536115c91f8dc308a6069c93080ae82d30cb41c1829b0436001c32f81690dbe02048b5826904d609b49018c790be217cc07491e70b86166c6d98d530092090c0518cb1085a0fa46d445c3a4ae01f492285c318da1d5c3ac86790cfa1c3c36091d51ac635941cd84050772457a901d25f04aa0e4c5e64c79a40631e28b5c65f02d201f40039245065a0e0c14d821b22d617cc62b85d31ace072c8ea86bf0cf21b2c2d7825aa2d705a451a86df00fa001c922832d07060a6c10d91e722d6494c6b281cb23aa1afc33c86cb04b616bc62b516b8cbe0944145829b043617442f8824324a6359465891d501b645aa930c0df1a791b7e0b48007248a06d48ec832d07060a6c10d92070dbe49841378a34a4c301f46648cc3198a475406f819b23bd1b7e21f844708a6114492b8cd31b6a36e4043841104de151423f8a470b5e1b7a0b4c007036a47640b4924f24c2332c68c8661032634cc0c18912a4cb066c0c180af011e498e349877f0d1149869308169000e493c6528d7901020fb41f48d7d1aee03a4216804b014549860b48007249e32946bc81b523b2198432f92070516020402483ed07de0fa46be8d7f1aee03a421683cd014212c40c8524f810a0acc131924f240d05a602e8169010a0acc1318267240e005c92cc0e500dd05a60039245036a476419683830536086c32f92231ab634646bc845124b203b492e816918ae17c4121828b1a96071c10386bd0cea1b5c1608ccb01aa09dc16342c1810200fc04f41698536086c32f8d8304860a2c6a581c7040e1b0433e869724be05a42d7892682d305a405782c11469497e2d78b82a4bb0174037925b8cc200fc0208194a4b30cb41c1865f0be635f42e98c56a3cf11548f35257889a11446d94681815e1a0434e52518d2e02ba927c0810566098c1408246a4971dc4381524580ae01646b15225838a099a8eac1cb040d0e0e1c191d5019e489402e91e92489492602e806ea48b329c06c8d34a3cf02048f3522599fe48941c191d5019e490602d91e8a40709545c246a38c32183c19f86a2a3ab0e0c040832d2476001c6ae82a500ae086c8ea8199036a06c467f8d1b00f649228eac3830102001c6ae832d249e49446b892030186032c8ea9245249547560e5923b054a015c10d91d5040e16146c5916f24823634057859b0d2a19e4387840924ab0e541ee51d5a4760a9402b86c10cfa1a5c8ea80aea407001c6ae832d070649446b881cb0102493c91d82a500ae086c30c860f07120c848fc9203067e081406691d90d82346c33e8697015e069c6c9846308be362c6c6858524a7166c62a525181020acc131828104ce005c00e920300de091a927c07b00fa346c6b891a9056649360138266a49733fc91d82a500ae086c924c0af0d2e19f4360832b00ae08148eb81c51ae2491e1598266a48b02048ea438387061a8a8eacd350336067468d91d519fd49068ec8d1b034e364c91fc4e70a910e0e0038d5d240e47746b881cb199a0cb491d82a500ae086c19082050d8219f434b838300f2066491f43839aba481c8ee8d7103960a9410d805706420814360867d0d2e333403c923b070648fe05780d31a6948ee2268451246b36348b78d8aa427166c1cd840887070e0c8ec8d1b033634d2003c2b7000e06648d746df949216e45264007865a48fc91a86df240e477415b839307020e1419a81b90362484c3308193043648ec137924108a601f413780d5000d490e8b78db8a47f1b7c90391dd247d48d636f920723ba48d491fc3931a660e0419a814b19f948d636f9207056e017c330921307260e041c28335016a06c40c9923b04de48d467b923f19e549066a18d29247f060c4505235828e052c670806d246948f6690916f1a4548ee662814b1981450e021914285930b240575239811a0b0c34592378f021b62036c04100d9487604384550199484e1c98d3507020cd490e46dfa4260adc36f81b5246208d411b8d0f029648d60a78c9ea4672f4c2dc8bcea4630734917c05f042548b606f91d28d3f1a7c915c7710d2d1b7e15b91ae85931a6c164867f8cfe1b7a914c22f1935489e9138d29035633ca913c1a3034e3432912c14f194d001e14d82c323a61b5c003805500b2)) (q (ReplayFast.packedGroup 6 0x27be3c1836304020e344f74ad18cbe0214040828d0fb127be5aa83631a3a1864307833b105d20b602b91d7040a489468c43638f060d8c9498d1a8f070bfc3c18ad7105a06c41c282d905ce29342e392a5148d20b617f878315ae344c4168389036a052c679482d85fe1e0c56b882d05b20b9c8ee8a4d1a324b0c68b829d1b5216d42e381fe905b0bfc3c18ad70c32183c1c281b5067e2b5c1c281b519e64ab46894783905a1e0c16c82cd05ba171c3ac8d2c8f0720b468e87830c32183c1ba92c513dd20be1ba8af6905b47641c786190c1e0cf43c18af706ea34041958d5f0476368a3c1c9ff05b22d5217fc2ff0f0631b456b882d03620e141738b891706171c952482d98da2b5c13491dd0f060bfc417882d1a322b4468b8c83053a072c0da825f07121b3419087710d82475a568c60b0c3208cc68a831915a229e2641ccf30c32183c68b833f06562b8a636c2ff16fb0e3c5aa4ad183ce2df23c1c2ff25220e345aa46f185961b862e885c486c74764944929d24310bfe30c860f05fe1bc43c986e106c62b5c3c191d9257e06c419f8385072606c456b838523b208cc17385c7065a2b4464181e718da16d46394c8385f218a41b48cf9028e0c523c1c2ff0de21e4c3c1836919054b3631e85350ce1320e641865c86c70d8c963cd1d23b24b1c68052cb9b3611346d2437981060de2963c14b1a6d4afe56b92b783620e22956c2390292326a1b1c37506c50de61328263004e031c8d44363a55a0dcc30c860f06c6476495b436384d234641bc8085038a099217fc36906c60dcc956836505fe0bf495e837984d23464042826504c6005c01581cf03aa02dc065829305520ad420a8d151a2e346c6968d2304ee015c102807f089a330c36280a30e62105c34d8713080a0e6468f842d1a4a038c1bc80aea55b0dcc95f8375255a186430792c7071a2bdc19d92c9846e34aa963c2411a554ab630c860f1a2a09ac68d92ad258b0cec961c23b1a554b061938d16a57f0dd41b992bda3b2186430792b7867a4ab61c78af686c70da41b0836305f24ab495b8ad119364ae4661827304de345411f8d1aa57709ac68a52b9807e03948a752b79a3a32a48ec8d01256e333c9578ce9028634da95bc27304de353c11f8d86a55b4ab4959cd1d256634da95ac17d01fa051467452b3a3b24ac60a48d00a3b306bc8ec52af810603f40c5817aa55b2b4495452ab99e6052468952a982be344a568cad703622b441c24ad785760ab40b44ad1a512182c30c839305ce0b4c18d8ad70b8e2b44952c5b506594a760d882bd02d20aec8d7519b8292051467046878d0e1bc23c8c7930f22466a8f0d293253a0cb495291e0a54f34642cd8d22a54b0af494e8007252647e41118229045e35246518043236301c405a91b0a547010c8dd52a18446359294fc2231a2d4a7615d929d057a46ba94ec2bb0192173a94dc4650b9d4a6622d80cca52f491410d8d5b040a071c6c182431a954a561f68d7ca5270af4948c1690726469a947c14919494a3602091baa5170394160528981fa47da8e5c0b50176472a943d287251232fc0c08cc2a513061c0c18cdea50f3384689818519894a162e385cf0ba210fc16452839a7a067468346a38d4633cc0cd8cf6a4d70664699819b033a34648ec8cfca3df02bc8f786ca870749ac1c18ccaa2e7010c8b952818292341293fcd7b22de35e28fac0850566098c13491f4a4fb104466384170062023a93dc1cb0b0a082a93cc05723ae08242c28d78a4ef1d5c8eb52718ee21b02935c27704de352a933c59b1ac9494e22684511aca45bc6b1469f80aa02bc34f8132a40716bc16551d18f261bc26ddc5851b75354e0648388998f021c8b7841119a6109c6da4a3781be036c64f4759979a16d491946a3833a068c689468b8d9615fe91b82c6870709ac66342c5968616d459e416982d2001c3514169800e480c0b4832d000e494c2bf82c51aca16e41c1467d8f021a2a33ad1d1058d0e0e003832d1ada16d400383830cbe19d451b8c5b240e479c2f94675a2de358c135826f1a92332412191e719460fb46b342c5865a001c0da91d902d215fc2c0925324460e0c14d821b00ae0b148b786df0eb237146e1826b08a6069c6a982431962036c05786970cfa1b048eb832123f50b16196858503960e0c14d821b1b66499c935825b0d9219d436b82c50586174c06a8db523ce334a935c5b90659499e19685850706197c1378cd323ce17cc6da85d30b72316a33cc32123ad160668b8d230b0a45bc690457fa4a606d48ec922302d20e0c003832d0cbe166c2bf8d170b0a34ac690858104d634541218c9b0b6a19e42f98c5a8cf3017422b854307c2347c26f83f51a4d16060e5926a8aff0cb492981b502d20e0c00383730b024764911859b0cf235ac36f8d630afe166c32f927103be09ac1458a368cf3113402e829b0cc2197c30b860b034e16d462d85f3189e19e46b184570a860f846b084df0776499a33cc85f0736102438786790d2a02bc06f8d30a267181c32e91330ed149d633892738cba44cc3c852718cbe16d462d85f10b1a317462786230aee466c937d1270e7549b66da86df1b9149ae14d821b04b61b2433a86d70b6a0b128f6c60723da1cea2c0c169065a160492981cb00ae166c0da91d924460e0c14d821b0cbe2dd42da835918b617c42c68c5d189e) (q (ReplayFast.packedGroup 6 0x34041108cf91a8233f41ad8b83036e053c67d85b1044a33fc68785bb1a22208467981b91a02088467c8d4119fa0d6c2cd85af170a341c2f6916f1a120fb468245bb8192031c96b45b1829e06dc67d8cdf104233cc03d81b91a020a8c67b80d90c32183c1a181990192031c02985b1040e16ec2e78cff1a221614682916f1a0e113405786930d2a1dfc3c086890d964bcc67e835b0b36097a2ddccdf104233cc03d8d0103320af41c8882f19c234442dd930e99bf031c05d81c50396099c67e45b180a6053c0db81b91a0220846798cfb19ee036466f807b0546186430783430332032406386c50d7a1cc43bf869b0dae4c549718391059620bc2e885b10b96344298ac1b7029e33dc06c882119e601ec67d81b91a020a8c0cc80530d8a1cc434d80af0d821dc436686910192031c9798cfd03960d6c12f85bd2627173c68852f3904206dc679807b19ee036406380bb04c609fc13493011981337e03d82a30332032406380bb19be1b1435e86c10e621dfc3b8869b0dae1bd4057837b06b633f41338263005609a420a82c31a0e33fc226844125e54c462cd8d74a61f0a9402980db015e1a4c34b877f0ee21b5c36082cb040e1d662e885ad0eb14c363c3876b8ed6181a985c1cb06b64c261348258a60f2bbc982c37516994c0e1ad837a98db031c05d81c5039631b2216c42d01414c06018818301194bfe6c28d411ab120860a78820a5fb0a7c14a8d86a5f70324063844d0b9e374a97ac59b1b854b9e1538d84a4530ca46cd51b18292351a410c82102ce4a748ec8cfb259e33f46818d070b3633846884d03819202ec8b784151a0a0e8c1f48d0299c3032406385ce904306cc0d891d90192031c4108d011a1a173c8d84cdf818e02ec8eb8205244a33f2410c06325ea208406c8a371a69208697a8821044a052469a4821904206cc8ec8199019202ec02992e70546337c0a48ce11a864abc07e8cc502f601e40bf92fb0d8a1cc491452fb818e02ec8eb8205244a34ca97ac1b325ea4be60a48d42a393114c8e452f5a5ce052497a52f78eae082297ac0c9018e19ac6a385cb25e335142f18d46a5df19ac6c252e98eb61bda697cd331a8234ba8dec2830bda0bba410d2e9036247640298cf71a02036415192ef07224b8c11291bd06ea20828ded1d9036234040d98d0d25d6066406380af0d261dfc36b82cb0ba246f2977d1d90366343497581b11a020a8c67b80d902ce4a740cc80c9018e02ec02992ef015e1a4c3bf868925e233040188cdf19ba03f40bd817f011e023420b826908220de46838cfd0836166c979cd09130a3442978d1d919ee4abc0aa8cdca5df01f403c8cfd25db09fc66052eb8896113c683916f1a094ba60d8832f25c94b9e0d892e5829234da971cd87065e33fa95bc2ad256d4b8639886d0a5bf178c2e352059a9a35c40429204a5bb0abc2e752d9a5b234b26a0c1cf1a814b6e02e81b709b604ea96cc35b1b0909fe040827f04c54b5e2f185caa5ab498c05752d38d2a02ba968cd7106b6361a967c08523e13506042827d04c9337e0a28cde9907350464152c9816a0bb2963c35b04b14b1602f8810a58701f412c41798106198415582ed016a039c0bc92bfa35203f40cb415b82b6054466e52bd8552099a956c36716a948a634d8691015e1114225844f24fa34f28dfc75b0d9d466e8d480fd23b2466c66e8cdf82aa33da17fc2ff255a346c91491bf19be0bfc10d928ca55b46fc66f82ff04364ab402d804101d601c2956d29d19354a9630c860f06754a7603482fea5270234948c6d10e621a4238dc08101ce0a0c2e146818d021c6a8f8c1d50562099a8dfc1571a2546f68ec80c90366172c68691b18cd634425c4c2ab04210c665c48318a2cf005401f819702f535066a08cf702c232626a0c151029a327a641cd0b1a82052465a4b89905e2b461b9838e94cb02d4060806c93df0abc22d89858bca172a408c2ab23790c664f7898510220bfc10d860b0c322b4453283190636013494491bf253e345c68d8227228a326a568c35105fd27be4c292bd1a3926161a582fe8eef1de43bb47c38d3602ba1b1cd1d23b2340217fc2ff0f860dcc1b147c385fe1f1433092c7130a344c8ec9289036247dc0bc8cf719c200540cb87c32356051464f498582964b1c17f87c302ae057c39691d919be326c02091b08e5b33cc9448cdc8e3f1cb439c879a8aff1e1c38f4363871e261217fc2ff0f060d8c56889ef23b22e246c38d0100aa34dc0ce857f018e03240d98da1190635d413391f10056357c20a82971b3601fc225922c9907320c6d4c5cf1b49320e22991668aff47645c48d011a6e067402a8d8715a219840be8179004e00a407e81971b5235d42bf8c831b4a459c21f844d243310546cd5167852a01f49164c839a6e3404330860f0c2e173c22d846708ca36746d085651b3213bc2a884c7186515fe6c38d75052a01f406f8ad1019610546cd8c830572357c0e5825b0b8a1b2c2e8857e9907361c6ba829500fa320c6d24da9a3b234040ce805506f2099c04e80cb05260ad42088da51b3601fc641c44d245931b61338d74971347645c486190c1e0cf24f7c3631a3a27bc3c18b89871a20ba364c6c922ce0b0a4f7c9ef06c61864307820f067527be1b1878305fe2e244f78d1697132b448f88b89071a284a5c4c65f25920a2a417c82f16a9) (ReplayFast.packedGroup 6 0x36f469d9257088e060c6634d3999d2338406380c9006e05ac0dd81b91b5206dc69c8821259e488c0cc80b500a602bc34a87810d4a1b2c38791cd1aa245bc99a80f502e60d6c97253359a02341c989931e9aa336641ad8d5099d34bb40ddc037259e03240638ce1037636a40da933c8377338401b8d3902d606ec41092cf2446066402980af266a1a543c0870f0d961a94911819919d205c40b7800b26820d6c6cc8da522de4c7c6cd4ce9833202d405d817f268247349a28d991a6e45bc0c081831b3633a4667859b008e101c20b80a0a68b0d6c6a88b7522de4bd633592f4a39b351c6d291cd06b609a49a1c173001209629a0d3331ae94cfe34e80aea67719ac6e153379b7a19ac6dc53099a2211346835219836e486297dd2cf0b9e4be26d4d2fb053e0a846d452fba59e35d42e792e6a5db00dc96792ed1a654be693f844d1b094a06973933e9aa305fc69d8181030633ac669871b23964c246a85265a5f2343290cc16b1a8b4a0469d41bb8192031c2e791c91b724bec980416ba4ca35146708037259e05ac5ba81bb037235d46d292190b36366a0ddc16b16ea4cec670882103760cb498cc5b916e505ae0b5933b1a8a4c646708821006e4b3c911819900a64d0c0579341079e183c30b84ef03764cdc1965343a676208401b92cf2446066434a87810d4a05bc07a815f19ed4d060dc933f9aea0a846d2533d865a0a84975d2eb1a654cee6a2931919c2208401b92cf2446066402981b51aea369415080af0d2a1e0438792192673484c6cd52199a8a032405d841507d20e8c6cb416b82d6486299bc2a119fa360426385bf1859486690c9335836a4c5e0af9316a43305fc6a2931919c234e44108037259e488c0cc80531aea369469b82a10302060c0578ce9199e1a5438d91cb0f02353c13486770d9648626a2cd4524c94cce98d8d84a4cb338441080c901764c9c97184149a8b49944108037259e488c98c819900a6338497380af0d321d6c37b8d39018e03041ad8d44a66312c4291532f882e1042996cd3303023392984c1c926113516995823b02be3512995c21706420dea994c3e91b614c9e01b92cf10424c9694e9323a54e34b2990ccd519b64c7e2cd8408885b02d405d842ca63b19ac6e35265806e4b3c67092651b094bb601b92cf25d94996699866b24c94c6e3358d80a5cf0a7c973531999c211442278dd3036e351c0a48d10a62f053c67b531586e244ca989c35b001605ca987c66b1b2534e606480c70b9e057c01b80071a6e00dc967800702be20846a38d131a660e441ad8b550b36032405d8d3d22de105469d83a31a714c068b78dc28ccf199c1ae9132a5e7131c34f5219806e4b3c6ba88212446032405d8053006a0724007825b072a166c90c52ed836e4bae0a48cfca4af495c6de84491b8d4a3e34980aea4cb018c6c081b7251e33f2921c35b13e948f697e82991ae900de06480c70b9e00da8efd2231a32072c6404d038896113c91e4c6d86b62dba417c44b089e366c2d8d16f1b3100de41781b5006e0b1e16382a5054e357a163cd6f0546369201bc03702be351a01bcd03105e06d42d88821006e35ac6d08d29058e36041ad8c6d089a1144668d2431b8531b61638d8103962084694807b0332032405d8053015e1a543c086cb04be166c6e1916f082a36e41d183e91b5d0b1e4108d2900f6066406480c7018202ec0298267005607140e784151aae370c110844d190216141ee8db8806f340c41781b523be00dc9328cd1018e31b4163822504424812636c1b50cd631b2163c4530332014c03d80af0d261dfc36b81b5190219ac06380bb1aea361c13182690b6a0b1a932c82f036a20843358d1c806f20bc0da91df0722114c410819900fa00dc68b8d1b0396089498751df88a6340c41080c90176477c94e8d1724ca4a9c8b784151a424b8e1d1927d87d2347a932c8210332032406380c10176014c133827f1a8200ac0e28cc31a2a01e41108c810b0a0f7469051df905e06d48ef866b1a6d477e2298d030332014c03d80af006e1a4c3bf8689105e06d4335807b018e02ec6ba826304fe09a49808cce99a319ac6af44c5898a130c89940658cd635d201bc4531a060664029807b015e1a5c3b886c10d2a1e0438786930efe1a2441781b5019202ec8ef916f0822105420b92e3074611ac8f392eb006e0194669818324f900de03d8d61199200dc0c1808e80cb01ec029858523aa01941f4926519a14bae69d8d3987d234e2971c82f036a114c0cc805300f602bc34a87810e1e477c8b7866b1b3a4b5e1f68d98a3bf01ec229866b190e366c687c59b16ea10242ddc35906ba199c2dd4d03905e06d441080c701b2036c06880dd1a2634dc6a38d35198a34fc13f91e71a6634f467cc35b19bf166c5ba482f8b62053c4108199018e02ec0298cf319f6343403d8cdf25d620bc67e82670056073c67c822119c234441528d031902036c06892ed19fd340e06480c10b0a0f746824c81a3be081a417c14f0192031c989814f19f60a742d88d0d25d62084679807b190206640298d031a0e166c5ba866706b20d7467b80d9015e1a543c0870f081216ee1ce839f226516c60a788210c32183c0dc81b7068634046798cfb0b6208941108cff19f2343c6a08cfd06b616ec688882f040616e4571482f829e06dc67d85b1044a33fc4108cf30372)))) (q (q (ReplayFast.packedGroup 6 0xb1c6d280af0d2a1e04387925527554e9e15785cb0bc6368a99dc445088233426e7c39d07da4b74163933722de01ec0d28053015e1a543c0870f07ee373c9d3933b034a01ec34a87810d4a0d6c0b980f100c200dc0dd8dd109be04ea9d3c6950f021c3c03d93a725fd373e03092548ccf0c9c105439f85520b8e042826305c603321cec3ed00f6014c05f80cb087e373c6d08c871b32069c8b784651b360b1c6d280af0d261a543bf87810d121a9438793ab000a002c1ce839f02e605bc1b593b10cce35d29d8c27f04c6333c134841b01214eae98f84031aea106c13f8cce9b9f10fc1f6807b00a606949d582c7015e1a543c0870f266e45bc9d68dcf274e4cee98f933aa74f19ac6e18d81080609fc20d8cd89b9f0fb402993ab087e01ec0d282c7015e4eb499b80370d2a1e0435293af07ee03141ca800b02e60d6c6e784bd07bd373e21f80cb018a02fc9ab866b1a1a36046e7826709be4e9a9d6c6950f021a940d2807b25fe4c4c9d653af9ad619ac6b753ad8d2a1e0438786a5034a10fc05c80bf00f6471c97f840306b6105c20c841b02e236c466d817f009602829d5c1a5087e032c05f807b08c211946d98d63054602bc34986950efe1e0434486a50d961c3c9858403000a4c4c669cd7904fe098c669826901214c2e15180b9017e01ec20b84190836369c669827f009635e498580a298db11ac33085651ba6351c97f855118d94ea6667827f1ae94e9e013813aa65b031430c860f265a0cec0a0532d834a032c05f807b004e03c407d826702e605bc1ad932ca74b069403d800b073605cc1ad8820a74734ec0b08db6a35f369415d8037235d2706235865f0be6358c6c582250ba627029d0c5450a92198430c860f055a0e242b484db067d4e7e6cc86df09ae34040a88d9ea73b0a4c2e7539b9b3a15746cf539982ce066c3518d37272f0cd41c45395a59e15142a4860f0c2e35f46ba855d07120cd42765351855a4d4235ac0370a8a1ad41ca839b26ee4e4e04384148d6b114401b8549097a151402983d707de161435a49c38ba216d45c249c1938216e44e1525f82be34fa5c2d25f17094e4614d82a51ab94e3e197859b15c54e3622c84631b694e2e02f82ab01994d4e6df8dcd0b364d4a9c4cd8504fe336a9a9d3531acd4e1e2239385a6ca471a6d5c08708be10541d180371b5615126d6c55d07de0fa46d65383810e10541d1801f0822197c15592ed019a039c8a5538187ee36da6d5c3ef07d236b42ae8daa9b8300dc21f85450892110c6df855d1a7a05846e0537b806e4de42a48dbd26f6135c0a88dd0a6ff0aac2e7537da4da34229bdcdbd0dbe34429abc1a500f64d5a9bcc46308ce36f29bbc3ef07da37042ae8dbea6eb0c9c8eb53738aba0fbc6e85371806e4dbc2a283ef0b9e37342ae8dd0a6df11642338dcca6b7117c200935b24fd4a56967929526b700dc2a283ef07da4d6a94ac459252935a601b8d630dbe118c67d854909ae05446b451b79b22054467f4d6189ae15a235acd690aba359a115c0850d2a1e0433b86930efe1ad403d805304c6099c1348017004e07140e78d49006a08ac00781e901e60c2c1f783e919c635a48db8d60a6db198423185490a8a033426b80ef0ad14dae0298585044232029b4c2a700f6069402980af0d2e1dc438180371af6356c9b58d790dbe118c9b48cfca6d700dc029839b0b0a0f5c1f684bd1afa11642a453698a9203d419784bd0d3d4d9e22c855d0a894bfe34b87710d82361404291f11ade0dcc163803700a64bfc1548221038e099c102801d004e0c8419781391a214d76233935d26cb0ae42e7535d806e119c2a4935926be4d749b186df09ae33a46bfcd7f02a233f29b1d3611b6635e42208d391b694d8622484431af634e46df535f85320a8c6ae535d806e119c9ae935f19d235e29afc4670a9212f40d2807b0dbe33a46ad935719f94d7601b84670a8a0fbc1f685cf056a4d6e6be855d1afd20866bd8d3910414d6623392dca6af03d4197869ea4cb374c01b93571ad60adc1c4833524c94d5e150845100f6014c0e591e50b0a32041128d929b5f45bc6dc83e907da36bc2068dc8a6ab35ac6e98db926a716145c1427f855209fa8f2c07b006e014c15683891a860c840cd91e49aaf01ec01b8053010a47c41598d6b04ce0e2415281c5039e0c846ab8221040a1b14398869b015e4d2e0cd8d4284130a9c1ba85b504114cbe137932f26954d469768d3ea69f057c69852ed810e4bb28d8c45523614d361d180e708794bb622a80ef25da10526d2c32d1b494ca69948dbca69700c40485349864e35928b4c225059645a48eb534784da44ca9a2c3f31b4d4cf68fc917ea363021c20a801f236135460428267003a3542921ccd5051a09bc92151b1810e46c42084d518cbe02141318267019a073c6a853278ba20b2a976c01f01994b9622d92198576173a8f2c1cb044e479405751b1890603326a8c0e9052134e622d8ce9856a173a410c3ed1b7d00de033803682d7374c2638d10806f208406480c702d600dc690916f0b9e4c9a0ddcd111b4a03d41ad8172806f208401b92cf2446066406480c700a606ec0dc81b71b523384674921922de4bb469c86a50f021a548d880ae9a7305bc0b880f506b63402674cce1037606dc0dc816b019233a469c8d5122de46c698492cb06b62dd42de91b09aa3) (ReplayFast.packedGroup 6 0x334a519c5bb04164b3c03d80531466323494080af0d2a1e0438785bb191a082c967807b1a5e36bc22c845f26de484c6df4c8d88ce116c6e44a338b76082c15592cf00f600dc0298a33250202bc34a87810e1e32346e5cd751b3a36949769338991b01ec02980af0d2a1e0436586a50b76322c1ad8b7507d205cc0b8866b0cd236c400480f901ee32346e6840d04b24c741b8859d2265322e33592fe946701ec230845b1b7e36746458a331af916ee10582ab006e16ec687c1a5273116ee2dd820b006e0aac6e545bb9a1e082c155805f006e0fb42dd93651afe36946d08d9922de4db46d4c85b1b3535fe15592cf00be00dc63685490a8a4dec9c18cdf06b62dd4413859b26da36ca66fcd7909ce135c6bf4c6d9b7236046e9916f06b6337c6e145bb80f6014c687820b05560fb46d480af0d2a1e0438792cf23ca31b46438d751b4a36648b785bb1b354796687937f041536be03d8dd31b0236bc9098dc298db14cc3358c6c907f106c41f4d0f84160aac01b8d0f1b970e2419a93169b6f11946a24dada4ca36025b5cb6f0a6a2daa687c3ed1a1e069442e84631b31343e1f6820b259e343c940807b00a602bc34a87810e1e36b46438d751b3236948b784631b3636842ddc59b275616ec5ba4dad84164b3c687928100f6014c05783ed275a19ac6ab835b26322dd26abcd8108c635e2697d2cf252a3602687c20b259e01ec029846708c2119442e83ed1b3232246bc8db91b6628ce1ad829f16ea02bc2ce86690d2a1e0435286cb02e205cc00480f901ee4c5412c485d834a069c6d045b188d619842a885650b61216669b829f1a6516c65b78c4704ae0ddc6ba420b806e1864307820b055a0e2419f85b1087e216496e82ad065a4724228844d24da4bb492b86df1b85216621f846b08864e8499d45b184160ab401b91f90b62216442e8d6701de4bb44c280cd1aca0cb404288610b36356a42ec8590b62082c156803723f2183c30c8389067e28cc1968d0f03360e7c69f854909ce03bc69d80cd0b0a2172687c20b0b6228cc687832c94670ab401b8d2f070921662d8820b055a00dc1c2866108d64e842b28a331a6235ac2a88c4710b24cf42e58c490b5e0cb2519c39f055a00dc1c2837314663694697c5cb267a0b9c11387ba8b6334bc2d8819b073e116469f4d2f817e082c156803723f20fb42d8819b073e4db469d45b1841616c4196934f1a1f01ec02982a5015e1a5c3b886c102be343a519c2a500f6014c05786970ee21b04687846b006e0ab41c483210cc2159451991e51aae3602687c037055a0e241908053044e08148eb81c71a5d28ce03d8053054a154462385b900d226a22d8c20b055a116c2d88dca93534bdc05745b18416119c22d86610aca119405f82ad006e0e141f68db91ac634ec2a8822716de311c4d482d904c628cc12a8d78873f069c9a5439d853a475a105c037073a082c6ce80ef073e10fc4c292cb05a216c21cfc39d041636740778037073e368469b8459130a0b446cc86df25610e7e1ce820b1b3a03bc643807b006e014c0d3839f130a0b1c6d280af0d2a1e0438782d11b3201848b78d9b10b603341548d0f1ae9216e042931110c10b466d28d5f0b0a216c42e8c5516e603342d782a918ae35d41688255146926161578984873f0e741058d9d1abe115c22d8d991b4a161462a85af18ae17b46d1420b873a00dc30c860f041610fc1cf92dd1b5a369c8b786df06864c249bd9253065e16f45944da7887e00dc2a292571b6a10342ae8da707ea36da6d6c43f006e15141e7845124ae37342c1c40d1b590e7e1cf91c91ba611442269301266d0e7e21f92dc841706941ce807b00a6082c1cf92dd058e02bc34b87710e06160c35a8d6904160e741cf81a500f6014c01b92dd058e02bc34b87710e06160c35a85450a9212f4299806326ae4df42ae93a30dbe320a2c1c0370a8a37349b9937a873f02fc065845908be4dbc9c68d671b7e161462a859b0b5e4da45d98c5705c2098a105c20b25ba4ebc0d2807b00a60e7410592dd058e02bc1cf83cf22de160c92a835b25ea2dd292ac061006e19ac6e48d8101de4c2a2c1c1a500f6014c05786950f021c3c36586a51b9a4bfc8e380ef06b6072c9898403104e05c412c8417011605fc13480a519b50e7e1638037266e160c2c2885b18aa2dcc1ad866b0b5e36041cf8c568b071a543c086cb0d4a069403d8dd3191a4bfc1ad81cb02e205cc12c8b730cd203e407b83710b0644ca105c39d24aa0b1c105933708ae48966e4866b1b99082e9d781a500f6014c05786970ee21b0406580bf270216145b9835b06ea19ac6c0922504154e060d2807b00a602bc34a87810d961a946e98c8d1b9a4bfc22a931d06b64b5e0e58b7502e205cc12c859d0cd203e407b9314a4ab032c1ce845b1b97171c669c5e31b950e76669839d006e49542a483ed273d495623192d68e031c046b0c7810e1d334e669843f0886111c22092dd238d334e1ce846b006e198466985490a8a4b741638d6124a94c2e04282a90199495601b8549097a0fb46b193571a0a136c9c04dcf810e1042669c39d08c6119c1638cd307da358a669c07b034a014c05786950f021c3c36586930efe1a2422f8463019602fc1f693791b664c2c20384030b360014669439d80f6014c1f6839d2676373c6d08d99034e01848b78d9b274e)) (q (ReplayFast.packedGroup 6 0x15e60038d5d02d2365432f858518aa2dcc4d582210af209442cd82551b1a28d48f3828c8af335c4159920487b70a9c07c820b25ca363a153c0f90416363c1ed82a71b16115c6c3876b1b290a9e1058d87034a01ec02983db1b2a0a9c05786970ee21c0c34a87810e1e03e46c780370af24b3c4c283ef1b5e4d9c6c845799b2a363c69784590d690f6e10580f91b1e116c9b280f90416363c22d8d87034a321403d805326be357405786950f021a9436583db1b1648d467486691ae24b4496b8d9287b7082c6c381a501f2363c03d8d3925a205cc0b883ef07d203c4079817f1b223624673804f0962049a07cc0370c32183c07c843f0886111c220933b238e4e1c90c857922de1b7c6cd8d6507b64d722bcc443088210fc6d98087082a0e8c9a243db8686341c1ad832f15bd03e6235820b0cbe03e42f983db000e07fc0b489af07da082c07c83db000e07fc0b489c10b7611ac32f85f300f6059c01b80531aba15e405781a7243e1b7c6c94579806e014c34a86970f021dc438786c10af235c404282b304ce0e2490281c5064208841024579a2de363403d859b080e11bc62d43db88d6082c32f80f90be60fb401b85791b520f6c9678d0f16e2174c3358b7718da0d6c66f854896e303e41ed92cf250201ec02983ed08d6082c32f85f30af2343c0d280af0d2a1e0438786a502ce358a1edcda90af211ac105865f01f217cc1f6803719120f6c0d281a316e221721edc0f90af211ac105865f0be60f6c6a28da487b703e4163807b00a602bc349877f0dae15e41f683db0ba619ac16582251ad235aa1edc0f9058e0fb4235820b0cbe17cc2bc8c8900c236a46b783f707e637446d883a107b636b625e84df26ae34426d4c57908d6082c32f80f90be60fb46d692cf2502343c0d28da89a1f36946cc8d750ba645bc6874da980f6014c05786950f021c3c35292cf08d6082c32f80f90be60fb40b391e508c636a28f2cdbd1af2174c1ad8b769b5b15e4235820b0cbe03e42f983ed1912118c42e83ed01f211ac105865f0be615e4644916f058e032c05f807b00a636b46d28d5f1b36174c1128c5b0cea166c13482631ae936b61f680f908d6082c32f85f31912118c06580bf1b5a098c1348dcb275d46de3358d6a9b9701ec0298db7844a474a6d6c07b00a602bc34a87810e1e1a94235820b0cbe03e42f983ed02ce36a6636866b1ac7471c6c292d926262ddc2378402991335146de4579841603e41f68d871b1636542bc876ba61e19a601b854909ce135c8db45798416118c98740f987da00dc07c82bb071215e49b283351b6d15e61058579243200dc15d8389064201ec029846708ca358c6dc8225052e069c8fa80af24ee35e22bccd8b08ca486207cc3ed041601ec029876b0af24b3c9b2923d08ce1184232885d191236cc6dc8d991af202bc1ad869516ea1e042ce86690d4a1b2c0b9800901f203dc9a382588af30fb43b580371b5215e40d281a310ba36645b8d23f1a0115e61f6876b1b5201ec02985791b32357c8b78ce9044a0a5c6cd8d75015e1a543c085cf0b8a1a9438780bd016e174433a826904de09ac6678d4f0092028c04f841702fe101c12a81708af30fb43b585ab00f6014c14c80af0d2a1e0435286cb1b5a0d6c5ba817307e6002412c826b16e615bc31d85870e8e1e4c39d857916e136b61f6876b1b5233a46bc806107e60f741d08d769b5301ec02980cb08ce119442e8d631b320a8c11280af0d261dfc36b93270b8d1dae2d5820b00f6014c6c38d8b190a06948b7846519d236349b28d7125a24d7c5ba80af0b3a2dcc34a863b0f02161c352874902e61e1c07c80f70ed535fe2d78c549a8b174c6694d2f9b0e4c3c6ca4d0f9b36166c62d4cd58b5e2dda669cc5b0b72315a4d7c5d3045e26ba4c2cd870cd636522ddc2c7272207fa12bc0cb017e099c13181c504d2483a105c0370416017c96782ab04ae10fc2dd898525f6173c8e48cd51b4a113466980ef019a16f44304cd5a39200dc636835b1b4e209c9b649858b7610fc15583cf0892113c66992ed130a495a669cdc91b7e4e0c2a245bb887e110c22384412709095e10582ab006e343c2dd820b05564b3c02f8167006e198412b8cd307120cd469785cf065a4bac92f80ef25da033404088610326166c3d28d3d03063352697d25f08ae3512669c2570b76082c15592cf00be00dc51985cf1b5235fc6978cd29b5336746d280ef25da36a40664cd380ca3612519d38d0b7e28cc6168c8b8cd631b2616cd9d08ae3662519c5bf1b9a115c6de45bf88b611946da42578b76082c15592cf00f600dc1e78a3306e60e24190833504ae334c1968c8b01ea16fc6d68549272a12f4150869e84af28cc105803705560e2419a83210b764b3c03d805304ae0cb464585bf1b5a116422f8d7d1b7e0a8461645bf879e183c30b853309de16fa645ca33041600dc1558389066a16ec967807b00a6342467e92ed0542341c616c0af2426358434a45bf80f603d42638c2d0b7e1a7a12bc3cf00f61984307861708ce116c646856509de35f46848b6b01ea131c61682570d3d28ce2dd820b05564b3c03d803700a628cc6699281015e1a543c0870f1b96322c6d7854527064a549bb921326e1322e03d805304164b3c15585bb1466334c94080af00be00dc6458d2f86b6209c33580cd01de3732669c5cb130a) (q (ReplayFast.packedGroup 6 0x82c34dd2a50b070e3498345438b7e150c12c800b087e00dc224844f0d3636846cd85830a891a6e005844f089203e4105835b0d3636ac6e0469b84a2197c6e191e7051a336413789f68b7f0964005843f01f200dc30c860f1b3a4d941ad8d670b7e36d48b78dbf08964df4936832f06862b7a2dfc00b01f211242278dbf1b5637222a1c00b087e4d941058d87001600dc30c860f0a86362c91a844b1b261b7c1c8857986864c1a2a1c00b01f2082c224844f1b1a36ac6c94259801603e410580370c32183c12c91c907b6114422692f9010a47c46688da7072245bc36f8343260e366a1edc6190c1e36946c2808523e20e4419d9306854f48ec6ca4259801606ec6ba825924fe1004225935d1b010966227936126b636020ddc43f19d1002e10582a7001606ec1968169045e095e4d685b9135508ae029822504ad06ee00582a701f200dc15d838903760a5411591a5064201ec6b3833526ca34242df8c8d01ea068c979422b854e06ec14a803700160aec1c4832101f201ec029822523ae1b1435e87310efe1a6c36b80af0596069c2e88c8d0b9506ee15380f900160aec8d2803707120c840298d7d010a47c48ee82671ace09a40e28225052e483a005c2a701f2082c03d803700a61dac0dd92cf247a02bc34a87810d4a1b2c387822b07b615e412c8d9d1b4a36648b78d9b10b6166c98f84070016003420b816f04b605fc134826f199e03a40524259946648f43b5807b06b62dd4413817302e2150c00480f301ea05fc12c826904de09ac66386b5266a19ac2cd8c6d0dbe36ca2bcc3db045603e43b5807b00a60a9c10581bb259e48f405786950f021c3c349877f0d1215e46ce8da52426366c04391e708aa4cbc667457987b608ac07c876b00f6014c153820b03764b3c91e80af0d2e1dc438186950f021c3c36586a5006e0d6c5ba882702e605c4005800901e605fc12c826904de09ac2a185790d6a19ac2dc8daf07ae12f42a446b599e2336c6ac804d0d6915e61ad882700f602e422c84551b5e4c84335809f19e201346ac454396ea197c2f98cd51b990f6e115876b00f6014c153820b03764b3c91e80af0d261dfc36b8d85247a0e341179203176908ae07c876b00f6014c153820b03764b3c91e80af0d2a1e0436586a5057208ac1ed91a51b390f6e15c80f900f60d6c413817302e20024079817f04b209a4137826b234a33bc66b8d5526ca013405c809e84570ae496791a51af906ee07c876b054e01ec0298579058e02bc34986950d2e1dfc3c087710dae1a94365870f0d8208ac1ed81bb1b3a36646d2916f1b364c7c1cc85431b2d06ee07c825114660b1c3b5807b06b62dd40b9800904b209bc66381bb24ce35ba0ddc76b00f60d6c0b980f1104a00dc029822523ae47541909261027206ea1edc22b01f21dac03d80530af20b1c05786990eb61cbc34a87810e1e082c01b83db1b3a36646168d7500c245bc6a88d9b016e150c6cb839908060fd420b83e11b3e122425e84d70a9614ec6d043db845615e41ed8d6f1ad246da1edc22b01f21dac03d80530af20b1c05786930efe1b5c153820b044a26bc5b883db130a030c06592611b7a150c6d883f507c236b46e84b71845615e46c2927f08024da464549af8cbe35f42f98dcd130a16d46694985810a02bc349877f0dae32040e28265104309a416143db810a0f6c153422b81f21dac03d80530af20b1c05786970ee21b0434a87810d961a94153820b079e2614115882106b6357c6d282250b0a4752410c07b16ea209c0b9817116e60024079817f0b720964678932904d209bc0278cdb0d6b03a404f422b8af20b1c3b582a700f6014c1158d5f1aea369411280850b0a315464081c50b5e16ee13282690ce908ae10580f90af226143b5807b00a60b1c05786970ee21c0c15385bb1ade356c11586b5236d08ae065845504560e6c6b245bb841603e42bc89850ed601ec02982c7015e1a5c3b886c10d261dfc36b82a7006e08944d78b711aa202dc9938821041603e44c283cf00f6014c05786950f021c3c994840d1b8e0e6c2dd4b71879e361493c858506ea2dca4d7c20b01f215e44c2876b00f6014c16380af0d2a1e0438782a7017e032c22c89af07b70f6c13149af9b0a01946d749858cbe359c2f98dcd104316146bf8c568af303e43b5820b0af216fc41092fd135e26142e289c18bc2368a4c2c07b00a602bc34a87810d961a9407c85bf054e0d6c413817302e200240bf825904d209bc13589850de3014c05786930efe1b5c37849af81f21dac03d80530416208497e80af0d261dfc36b85790b7e0a9c3788d66904303e43b585790b7e20846748d74904303e43b585790b7e0a9c03d8053053202bc349877f0dae33a46ad8225264e03e42df85c48ed706940cd8d368af315e43b5820b25fa0a9c03d8053015e1a543c086a50d9620846af835b104e05cc0b8800902fe0964134826f04d62616664922b1a912086349877f0dae116c378c2250de11dae10580f91b3a19a61ad838d169915e603d80530af2116c69c939d1aea0694057869507d21e046c18d770d4a1c3c2f0840d274a172c41080b70b77100c20b848a8af30a9c07c8d671afa36741518085056a098c0d283db84d2372a153c0f9041600dc6c782a707b6365400381691aba15e46c5923508ae16ec6b8859b044e26b22ddc2b31aa1) (ReplayFast.packedGroup 6 0xd406c85430289036601a803701b203749a88676828b16fc1ed82c722de00d400580531a2e348468d8225052e0514196816908a216148ef87bf23e90f6e1ed814f006a00dc15b8389066a002c0ac872c8a870adc1c4833500164aaa1edc0350c32183c1ed854323b219dc2ddc33f256d150e06c800b1a250f6e01a80370c32183c1ed82930712150c8ec833e8a87002c95443db8b7e0b1c01a83730016346c6918d1707b611348d743db844a002c691807f006a00dc02980af23ea1a5c0688d190ee20aec360867907110b1e01a800b006e186430782ad07120cfc8ec92a8806b002c01a92b2854f119c9b2415b887e4d920a8c46126c900d601a916f010e002c01b876b006a0514043803702a205f4014841507da115422f922482a3002c0a892e3272505460058455082105168b7800b006e11849c98029074646a468f83e91a4100d60a88035259e0344041803702fa03f48ec86b502a200d496780d1010600dc0be80fd23b2002c94e92cf0a8500d61538151006a002c01b82c70b76020c8ec817d01fa05140d482571a0a118c0ad4145806a054415382c70b76020c01b817d01fa476435a8151058e00d415385bb0d7a09440a2844d07b505161bc8083006e05f407e867723b20514644807f00a609a46db46bd810600dc0be80fd23b227dc5bb45bb801600dc69680d11a36348c6908d1700fe11342dd81a904ae1b7c67945bb844a036c042800b253a014c05786970ee21b0435e8cf3065e26a410285ad038a16ea35ec00b006e1b7c4d742a782a20a9c9678c8301a1150e35e85430b362dca35ecc2d1a210a9e01a8151058e0a9c2dfc03723350a9e1e79257001634b46918d17054e067c68942a78b0a01fc0058d1b044a036c029832713510546153936502a1056e2a484d702b6342a0a8c2a7006e00d42df8151010647640be801b01fa00a41ee86bc828b33fc0a28ce682a34d7c00580371a46348468b86f10a92139c26b8cf302a2349a378c00b00fe346c06d82571a52340c37845bf854e4d94153882f23b2315c01a8677010600dc0be80fd0b9e0ad42df86b498af06a40cf8cf68cef036406d8d348b7f0e6c224807f26be020c01b817d01fa476402980af0d2a1a5c3c087710cee1b042df8c57191333ec0a28ce298af020c01b817d01fa03c48ec80530396003c0198ce719ba089419791d6905f0a9c0058d2b0b8a1784208c3ed1a490a9e01b80bf08ca0a9c8ec817d01fa104435e4825a5fa48f46b84411817e00dc153817d01fa476422d83ed105e3422153c00b02d7116c2328d2507da348201ac00b006e00d468e836301064ad201ac825006e198432f803502d64b3c1558669054e03442358087082210549a6938a82d700d4005803702d6315c043916f082a3484014817c98af05ac4128035006e315c33482a91907020c01b817d01fa476464186b513ef020c01b817d01fa4764005929d0b3627da641c083006e05f407e91d916ed315e00580371a4234b40688061010a0aa4362d36d135d05ae01a800b006e315c01a803702d6152425e8825058e466c1e792570016014c6968d171a4603442c2839b1a820f5c68a8705038e088439886c5040d05ae01a800b006e05ac62bc087082a00a41d191a924f905ae41283cf058e00d4005929d006e495c62b866905524ccc03e92f5010600dc0be80f123b2002c12b8d1102d635bc197869f01b2351a62bc00b1a5a26be3358d288cd3198433440d180164c9201ac03501a2032c0628825259e0a9c8ec80bf006e26ba153c00b253a00dc6928d2d25da4a9a068c00b006a0a9c06580bf104a00dc0688c8323b205f401380fd04ce315c8b792ed1b69320e69284571a410a9e06580bf00164a7401b845926de117c6928dbf02fa166c01382671af903464128035019600dc06892ed244903460058257104a0b1c06580bf006e03448ec817d004e03f41338c5681a310fc06580bf00164a746968d171a464a9c03f8d4104fe099c68a8cc3038a03449b540358196031405f8825001600dc1f682a704ae320c96792e7006a47644d7c17d004e26ba642c66b19a1320e00583ed054e095c41282c719050a9e06580c5017e002c94e803726f24db422f82a70b3636ca641c0cb017e00dc01a91d902fa009c07e826718ae45bc35ec6bd1a09315e005929d13ee2ddc2cd86b4806b037421f80cb017e002c94e80531a4234b48b792a71a46350413f826300fe34546618269015e00d420d9263012130b62cd8cfc96ef34445b9c14519e11ad635a8d0696e336142c28d5a907f198432f80830102021c6618439107e348a4fbc54319f926be30c860f067a08624d5c2a31ab526162f18d2a8cd3020c8fe817d003603f433480cc904b0abc2e7800b08ca02fc4f78037104a0fb469291d902fa342407e882f828a33ba412c00b006e1dae69091d902fa341407e86bd828a33aa35ac14519d919a607381968b7f476467e8083006e05f407e8543828a3392153c00b006e34846bc924d02f9095e0d481ad1a1a4764694420b9abe36946cc80f98b0a3152005c0670416002c07c8543065a001c0b482a724a6089412b454381f2002c21f921884b3014c8b440f984160964334800b0a86472407c92cb1b4a36848b784511b4d150e2df8543057246922a1c00b087e00dc03185430d6a20bc6d08d990a92139c26b8c828d6b))))) (q (q (q (ReplayFast.packedGroup 6 0x214154826704fe198430c860f0cbe185c4f7843904b2119c23280371a52348468e8d231a2e3494661825708360d0c67984ef065e131c57f40378016096423284670cbe198413f89ef08720214154826704a2183c30b80371b3636749d48da11b32095c20d8d0109de0b8e2638be284b302141548267003a0b8c2e5403780f600dc4f7800b010a0aa4131826904ce09fc6a08251248a4d8c12c82570c1e18641a192dd017202141548267003a005c13182d1a42e4c1a160c65f0cc210e46848cc108362d741ba8b0084b3001c0a28cb084af009c00e86190c1e0b020a2c007194632cc6508c8f054600ec20d80d700cb4b54048400b801600dc15381a5034621746cd8d751b4a340436f8410806f00dc68e935904ad00de9ac885c80171864307800b068601941538037028a366c6af8da51a02166c1958b288457001c654806100e2010401f925b250e24520a2c6190c1e0d0c1158327028908ae1ad8ade828b0ca467d4133848a01c206ec007194632649c78cba806f019415386190c1e002c1a18037000e32946ba8d7b1ab633f46c2805b01d6015c07a832f089a037498d84630a9212f49ab81330d421d6c3618d3301a6332c01f8071228a086c6a581c7040903766bc8b71164d019630c860f00160d0c00382af13de037468e8c9b1a4a016c075806508ca20fc06640659a2e33cc197860f0c2e4d6469084ef00ca34a206ec2af0016037494d86190c1e0d0c30b935909de05146af8d991b423404263832b162d05169ac89ef06b6185c30784ef0cc2159456f8b6b1ad60cbc68640dd855e18643078343000e32946ba8d5b19fa016c075832f01ba119440380cc81bb33f4307861726b235e42778d8100cb131c58b400b80ca002c153825904560514075805d05a2366c69b8da510b6166c066925d01ba24540c18cce882b368469b86610aca36741edc551188d0b4636f83cf054e0b4467c8c8485a30d6c075805d1a8e209c066925d01ba238c163c18319b508ae0a280eb04560b446cc422b81d601741ad822b1aca36cc6e38585170a20ac06682d500e908ae1ad8661045615142a484db0ad206ac6ea859b170636ec6b6422b86b608ac2cd866b26a908ae3308dd3045606ac2b282c71b990a9e99182fe84b301940058145087e00dc91182a70dbe116492282591b3635946d9816b1b8e02bc34b87710d824d2493d42598016488c0328145054e1b7c22c8533006e0f6c12c44118b36082a1edd245087e02e4097835b07b62dd42cd8d4701c202bc34a87810d4a1b2c8e6817087b74d4c9be42c1867604e2153c2a7079e115c16086610aca0f6c6368da087b728cc1638d371b4a15442cd8c46858f0d6c3358b6f0aa2351a153c46903560a9c160cd9b263a370a153c2a71b42374c1ad859b26a90a9e11582598416166c6d2422b8cd637520d5c2450bda164a0a2c007195232c467c8cba801727bc01b81451a4a344c070800b25b9051696e89ef00ca00dc233800b028a03620b5cdbf01c234f20a2c35b0cc215945b781c108ea34fa06ccd9d01c234da056c007193e038465940659af602b46c2844d1ab6015c0038ca501d6017401b92231a66019406c80af01a6332c04080cd01bb00fc075805d24ba01c416682c081b336142268d5b00ae1a5c3b8870326821b7c2a48d79097a0e6c5b883d680cb36140038ca501d601946c08d5708b235f41f28d771b0601de022824500ed02b60038ca501d6017415780ad019a004c03740ad9af627bc6be8441055e356c02b8d75000e329401b92230c32183c05f8465015a02bc06b8ccb007e46ac19d930705ce171a056cd7b1af20e6c2208007194a03ac91186950d2e1e043b8870f0d82100c20b8419083635dc6658045014646ac16c9305252d00de01b829f053a357a01bc9ab1ae9002e232924508ce10fc4f79223015e002c1c780ad006e4b0468e4037800e00dc9828ca901a309146d14037887e119492280af0d2a1e0436586a5006d02b621f8465248a02bc34b87710d8202e405f82af015a345c416821b130a0bca056c43f08ca491405786970ee21b0434a87810d961a9430c860f067600dc10d91d7260e357a01bc0b9055e0bcc17685e304d24d0c1ad8da2806b00240b9400b8d321d6c39786950f021a9421f8d751a3235f46c08d330aa214ec25e932c800f00dc01a80d900160adc1c48335015a001c351814508be19a2003c0ad0016001c01a40ad806a002c01b82b7070a0e4c0568035001600dc15b8389066a4b3c33481ab028a119c19640ad806a002c01b82b707120cd496780d9244e0a9c068400b806e0374043800b02fa00a420a845f0289002e06e8087058e036405480ad006a002c01b8d171a3605ac68c82b30712099c190802b045610520b5c2c70016346c68b822501ba45bc6908401006a4a740b5832d02d216048f5893d240e479c208416b81b202a40568035006e0aec23083890b960c842e8825881bb00d401b80dd010605f4013924701ba476401a816b065a06ae06c800b253a49ac2cd928282d700d40a2815188ce48620a2d1d901b205140a481ab1a85051667b81a11a19037616380d9015202b401a800b006e014c68b8d1b044a037404291dd0566099c1348389038a484206ec00b01b202a40568035006e034468c82bb07120c8412c85d102d6172a003c151000d03662df803707b6) (ReplayFast.packedGroup 6 0x8f403840d9a59e0b1201ac00b00be001c15580d9195208e40b580d91b36002c9678d75006a36942cd8007195203ac11c8d3700be47fc16340d980160aac02f8007026632c411c80d902d7084c00b913a81b3036409982c1000e32c400580351b8e4b3c6bd81a52502488c6df816b088e082405742c180aa016468386771b65082634c875b0dee0822099c00b006a04cc07582390556017c12b821284130d6c11c81a50556017c9954133a59e001c65d8cf9194900d606c800b0556119c2e585e31b46002c15580d908ce172c2f18dc500160aac06c84670b96178c0a289ef0b564b3c91180dd047203ac1c782ed05820d6c164803525e227bc075823900be47fc104403586b60a7c1348133034a02bc34a87810d4a1b2c01a42c9828a119c02a80590f3a34140db938a85834b3c6c1422b841234fc06b8cc4841303840698cd6826711242208db481bb001c65c40d980164b3c911805f000e217406e8ca91b3635d469b8da1047203ac22580d91b4a4a042cd885f04563664909870f0f021a5405780d323fe333a06ccda10896001c65480eb047234dc967805f13de05146ce80d91b3216c402c839b015e1a543c0870f0806106409940dd80164b3c06e838f04120b046c0420985824bba0e2d1ef04bd037642e800b05564b3c91189ef01ba03ac0a281c504120b2411c838f05da0bcc13485e30d361a5c07082c11a651a6e1608d7c8d2f02bc34a87810d961a946c1835b006b00d496342c9853e21646c085b11af90826155843f0b9d0716330856500b235e46dc8db51a760d6c2a88828828b11949b240dd800e32941ad81448017037468b80571a4601fc0058d1d26be346c17f83911a26067c06f820905920a9c6968085089a02bc349877f0dae1a5c35191d3059609a42d68265038a320234bcd2d1a36197c2f9869b1a4919de0db86de8593347468b86190c1e0b242248d21260e0d0c67086de859301fc33b80df033e015c05786990eb61bdc349877f0dae0b2c16482690d2e346404291308d2f0bfc12a837b04062d4a104c00b01ba346c68980df1a3a067c1c88d1700ae348c03f935f0c32183c6948d03015e1a4c34b877f0ee21b5c360833b253e0c9c1658adb0ff620b42e882090196171469646a3800e326c076821d1a2a450c6954543808a44e206ec5431abe002c6c3829700ae366c03d8d370336037c06e8da5259602bc349877f0dae1a8c11182cb0ba2174c6ce913f02c64e6a351cd37033601ec6c380df1abe015c14b92cb015e1a4c3bf86d71b4a0e440038ca90d6a03b46d191430d46353c0e38c810eb20b2a35acda11b4a34dc6c386610cbe17cc6ce85650aa2174c62440dd9b0e34dc06f819b0722357c14b805700f6088c35e8da101ba1b1405784491b32119c67086b48d8b037c14b86c481bb361c69b80df01ba1b16349877f0dae19dc16546bd80f6112c8e98839169a2ed41348255226235d235ac54527361b7c0a68d008d47001c654805b0436087403880431a9d19de23386e08cd319a401f80e50ced199e02b86668d4336146be869b8ba648ca33cc0e3088a02ba33bc007229e32c2334cd7b1b1a197c92145bf8d3202ba2a1c00b0d35104633081930582332c69982d1830623d2162c007194a0b061ad8b4c841705fc0b840dd888202bc07180e11a690196072924e806f05fc0b6400b801602ec06380b50192066401b8d1d1a46345c03f8057054633841538d2d1a8209fc1318267089a34546618269002e00ec06e806501a6344a06ec0071936105c20d8d2522760b7424540378016031c05d800701ba32a401b8d750582099a01bc0dd041636940058d9b006e166c16242c79b3a366c330865f199e10e40c9841b0306241a162c007195202d4068822a84af005c0384133a35a365a06ec00b018e02ec00386190c1e082c06e8cb11aca095c1a18d07065e0b146bd826702663712162cdc706b62b8c2dc8ae081bb002c06380bb01ba099c0158037019203041ee40dd8016186430782570686082c05a80c101ba47a430c860f068619840c982c506b60b1c2cd8b7c858f35bc6a38cdb1a220cbc0c188c6858b356c6658cfd1a660cbc0c188d084af082c01b83cf001602d406380bb036e104492e82c5002e00fc1338256858b02d4060806e84af4ccc1ad8c6d0cd6238c1638d468417338400541458cc215940038cb71966327c2a88b6e806f002c01b8d9b1abe032496e8da51b3216143308d370416166c6ba93a904fe060c0c9891281bb001c652835b01b900de30c860f06760e3c983400b801602141548267003a00dc0a28d1d1a5a1b140a280371a5a345c68e86190c1e34842c282570686150c6794145801602141548267000e051465482c18266368a0a2c07b006e002c04282a904ce0074131826904fe350412886190c1e069416883cf26da16040a28257068604cc1608c851b8d0b0632f85ef0cc210e416085bf058a0cbc6b642c5964e16e416245bf9ade0cbc2df413381d6007400b81328b7f37349c4841b160105160038145196116060778457019905160038cbb089a328c02b81448a870cbc59342d1801602141548267003a350413f826304d200dc03d81a50a8603ac30782570c320d0c00b82d08a87495c922800719620514208847581de1164066425780160214154825704cd10460038cbb04b319ac65b40378016)) (q (ReplayFast.packedGroup 6 0x2c30c860f006a47642dd403580160ab401a83890702032403291dd05c2172c196815b001600d4156838901920e0403291dd05c20342032c00b055a00d41c480c907020194036806f05ce172c0b5406f80160ab41c481b5165201c40038c990656328a036c06500160ab401a8389070219840c9807302f201b448a4065801600d4156838901920e0407c800b006a01bc0328071807e47148e1807080cb002c15680350712032403285cf054d01960058035055a0e24064838100ca03e617380d18b9604ca032c0350cc2002c0c982ad071201bc0648381238601942cd81ff0b960b8403688e304aa2292036ca65250d01960688d32806b002c15686190c1e47e419f81b5070a00d40758065010a477495e82d904ad019601a800b0c1e186419f806501f20ab40da838500da05e615682e70b8e05ae196815b99a616d462a406d8cc2064c07591f90c161864036831b250e23041a8889480cb002c3078619067e47e4032800b036a0ab4075803f242e0e1207cc00b0c1e186419f81b50cc2064c07c86df26b20cb4153859b1ab634cc6658d790306161448940f98cc2002c0c9803501d60ab43078619067e06d41c291f90cbe03e46898d291a320a9c66189ef087234942b2855108362d7c4818255250e286c16c806c81f319840058193006a03ac156860f0c320cfc0da838523f203e405f815b1a66166c3d281ff250e172c173806c82b719840c980eb0f4a209c0c19287199601b412a82d90fa903e6005839f006a03ac3078619067e06d48fc82ad00fe033421f80f91a6234cc6628057053a166c0ff89ef08ca08ac69f8d3b015e106c1cd869d0806051637d871481f3002c156860f0c320cfc0da838501f20b9c2e38133865a16bc66940f9801647e401a80eb0cc2064c32f80d100da4a1c4718255114a036414740d19ab6332c0c1888f043e360c8a18d4a806b002c156860f0c320cfc0da8385000e198464d8c9f194600d46a0827f23ba32840c98c8f05b2087c0c1888e806b001c65180571936002c64f819b055a183c30c833f036a47e4190807f194a0a7403780730102039c01a80cd065a10fc068847526da02b465680af0eae49ea068c00b065a001c65182ad01a2160407c8cac81a3001c65b8c9f0cc232cc2b283da80e7001c64f82ff0cc2064c6478183122901be0038ca50b3600d465d400b800e1864307865f0016059c8ec806f071a0cf418c80731962341c914805b15b603449678d7b04aa278c146828b007e039490540d180e634f4039806f1b1a4a846b2838d0c32183c00591d9067a341c9148d9b15b61fe40d480550532059c18c80df01a235ec1bc8269245a16f40dd8dc681a3475c12a921480e701fc00581670c32183c8ec833d063201bc1c6807301a2086c09983631a6e361c02a819d028a357c9678235104a35d46a7859b04d636940ad922c828b059c1b1832b15dd04ce005806f0c32183c8ec833d0b050346005806f00e6002c099805b01a202d403840d1801604cc02d80830cc247f40be80fd2356065a039d1d90106001c30c860f19520e4403991f10af101ce8ec80071932327c0398143192501ce0038ca5194e197c9578c8f051a09bc505406f8016059c03780d104361e0c11c807281a301bc967805f001647640b386190c1e197c1c7833d02f20c644088b89051e01cc00b80e700e101ce03792cf000e32c465280730b3632ea037c00b000e01bc65480d1000e0514654406f8016476430c860f068601bc0758133229d051609980eb241104ce02080830cc2459a06cc043228901be0b383190106001c65880351976166c65282a904ce009c8d481b304b100d615780070b8e178c65c400b80164b3c01a8d23054e0514690844900de346c0a28d2100b234749678d19053e001c64d92231a26067c06f80d9043608d495d91d281b34b3c68e8d13033e346414f8d1b01be001c64d92a31a360514690805905724b3c68c92231a2a09ac942406f806a002c96782a700de34aa039c007197201be15592de806b002c967922300be001c32f803500de32a46cd8d871aea01cc6d2859b01b203b409980710082010c01f925b05160e0c94388aa8267001c654823d1b4503660378d9b00164b3c6ba9223006a01cc6d2859b1b0e0e4432f85f31b3a174c5e94073857201cc22d89c10b9501ce0ad8d370336361c06f92cf104a05146cc8059015e1a643ad872f1aea321c3308d9d26ca119c2b28da10aa210545b7853b0b3a0d641ae84c480df00d41c8800b259e001c0378669196101be005803507220364039813306b605ac076805f00dd08260e681f8826703b41c892cf00be04cc01f8071047a360a099cd330cc2064c1688cca80e704cc005803507220364967805f04260d6c0b5820924b201ca104c441089a3732039c00b259e00d41c8813304260d6c411800b259e00d41c880d900e608d411e821b0266084c1ad81a5104a488c6ea89c3041101ce005803507220364967813304260d6c0b5805f00e5084e32f85f30d4235c2099c00b006a0e4406c92cf00be0ae4099845b0b9617846c1835b02d6108a104c209042634d406a8cc48427037c0698ccc841302bc349877f0d12082469a8d4d199a060c01d8273011908261c1867482d7010401f925b250e238a099c00b057200d41c880d9259e017c32f93650172104401f85c70bee) (q (ReplayFast.packedGroup 6 0xcea19cc3390c2a0d0212ec00906423fbc83d906f20e60d6c14f86b51e0e09bc12e86cf25d2105235ad2b90d6739740af900c86f71b3c974837a80df0a5403746ad80f248e2354c05719011a9e02b89a88d4b01048a746a380fe4c7a350c05924f51a761fb91648af718942bd416d80f605b2102c0570409024603c809084b701f412d416f80f605ba0b9c07b02e5023603c808c880b01fc20243d780b20f5a0b8c07b02e1081e02b8206880701fc201440780fe101a047c079011d024e03c8092862b18a418a44a38c4e128a253c627094d129631384a48943189c250425f80fa097a204c07f0811127e313849e84bb01f412e469ba24a23fa2bec6250af915d631285748aef18942bb46998ef21d2a34bc7790e551a563bc87088d271de439f46918f0e1c5a344c7710dd919ee3b886b68cf31dfc94746778dfa1ba2334c6fd0da9197637e86c68cb31ce439b46578e721c9232ac7390e31182e39c870c8c0f1ce435645c38eca1d522dec7650e9916ee3b2870a8b6f1d943a044238f26108a2d8c7930e9d16763c987468b071bec37f45818eb61cba2bcc75b0ddd13163ad86b289771e3c32e44b98f1a197225bc78b0cb912d63b78606885b1db430344238ed2181a20ac35b034a0a7c1bd439d80ae0e72209c0e5007e4822208c05f1711103e296918483b3191c0ec43e3809a45c21f0c061226d0f7e076913c814f020405340a38102028a18ec62f0639084602f821087bb021c20743db810e104a10cc05f0431085602f8214842f017c10b4267810a099a130c08504c1098e042826284cb021413243d18c5a12da09cc05d027104fe02e813e828301740a0407580b601d2050c0810141027e040809e814b0204052413d80ba04f209dc05d02750e7e31684b8870718b425a43798c5a12ea18dc62f06350c7e317831e86c718ac32a435d8c5619620bbc08302ed05ee041817a868701841ef432f80c20f8201ac40100690c661d4915a85ff03b48a142d180be448a003c007196d0b260038cb4858f001c65942c5800e32c2160c00719590a9e0038caa84b3001c6534257800e329211cc0071945082e0038ca083ff001c64f4179800e32620b5c007192504ce0038c8e81e7001c64d40af800e32a2032c2bb25310026032800920f642ec7fc90a1052e01ec0e5901f01be02bc78a826f044601ba057d01f22d6057c741406f8d92096a004c16b001201bc14c80af1fde38ac77b8ff31fd6089403c826f0396096c0dd8256815f02bc01b807b05320d6c0e5825f01e6089411c40f3853238dc12c8de8815f01ec14c906f1cba4034783835b01b6060c018826f02f101ce02e91f2801305ac004806f9fea41cc007d09b00f60d6c15181cb001d00260b58009006f39b40af9010801305ac0048064801f097c366877100dd0026004800f1c5600ce0af8fea801f072c02b807d053201741ad825f0d961b443c087310d2a1b64354800f006e03ec09c813d0066036c11281a505320b0c134820b239500ce0db80b501f6011c0d28299010232bc71b8eab01be19e40578ea7089e3a6c0b884df09ca05fc09380a1085a195a007c29900fa072c1ad825f0d961e0434a86cd0ee21b0433d81a500ae03cc03981811c6e036c1128033015e4754007843f072a0f441ee9032806f0a6403e81cb06b6097c36587810db21a5436687710d82069402b805d1bfe036c11280af23aa0b2c21f85d10b6e3dcc2e680b7018e07fc09c400980fa0a6402e8e5d1fde403406d81a506b605547a980fb027204f405a81b7211e0a9c3c086a50d96097c0998009006d0a9e0298695015e113c84484df02c24232037c6c100ae0c9c03791d683ff03c400a835b00fa0a64040825f00e61b2c0bf8781013e1b64410416b82d63fd4839909b054601ec0e5835b04be1b2c3c086f3034a0c9c981416b80ca0a640ff816b1fe601ec80880df22d63c2c0c182a700ba492405a8157027203ec7aa42a7805e010c829821d04ee48e20b5c29900fa072c8b5816b1dee3fac137825b0d961e0436c822304ad096606a826f0306096213fc27f03060604768427f9e0606147a6425980fa0d6c12f86d10e621a4403980010119095e14c822a82d7072c03e805705320d6c12f86cd0ee21b04193816a84731b343b886c100ae0a649ba422b81be0b0a109c32700e101ce03e81a506b601cc0b641ff853241bc7f7807d034a0d6c80680df22d63c1c137818304ba1b4439886910d5207fa0ddd2370d9505e6949825c80cb01940bc8fbb0296407a0bcc1791fea41cc84d8fb502fb01ec0d2835b0546072c197825f0d961e04379930282f34ae40dd81791f5e052c8084179853201f40e5817d02f23df20ffc08d000205b20bec1cb00fa015c14c832f03fe0cbc0e5807d00ae0a641ad817d04bd07fe77b826f04b605f60be86cc83770a648378fef1f423c1c03e81a506b603d4137825d0da21cc4354816d030640320bec7710d8205aa0bcc35b04be1b343b886c100ae0a64036816b8446475a0adc01b00520f72099c07d0102097c12e81c904d2170c82540d180c20f8a039c25f237e1a9a032c06500e601b40688e5d029e3e8207cc7310df1034603780711f5e053c73640718546015c0d2930300e2475a037c22300dd01ce741814f1f7501c636087710de901be1138e7880db0c9c1948fa080cb38ac0a78f7c806b) (ReplayFast.packedGroup 6 0x19b23bcc47122ed1dde03785688ee313cc8c4476f86523e8a3b6c56b0aed1dae24884f309411da62b585b50aee16243b2c59d0e751d6e2ab87598cb21e6a3abc5250cc91d562928382825b03f40bb4129825a0054094474f8b5e19ba3a6c37325991d2e3498752879b189c39f84a6878b0f1400c83cc8e8f12dc34285da8e8303a4051473f8cae12e239cc64723051cde31986508e6315fc39e85750c02127a397c64b09dd1c96325833c8e2b124c1cf470f89260f42386c62f0cc91c0e39084a08d9307c438446c7823e0de2361c46b0ab11b0630486648d6f048418e46b385c20e4a345c2e107211796090831e885b1ddc3a940ab85b20e32036c0ab00da0cac83d43a782420f421bdc5bd085907166e793930746452a0e0c529032d05f601f80a0815701b47dd40a98b4e10ea03bc10902ed00de0758076806707dc0fc83030635002613581c90d15000e0018009006600da033c04f0d9100ce075901102ae1c0a004c03300ce00cc06780091c563fac06992411ded002601980ab0152033c359800302fa00241d38e3706f6034c0e082ad029637a43878e1b0102017407d81b500de04e409d8eab064212f41ce81c50d850e9e35b803280130a7436080d9019e01d48a7821b007e1c3439280d3001105f6019800302fa1cac71b80e11d4d05f638a80cf24821b02019c17d006605f435985e50d6605f40af83a7203d179614e822702be1b1a2c0c581088a113c8814581a22e110c88243a7844e0e9a13fc52b234505f6359829d0396015c03e800304fe38ac71b819b0d8205f4077837b02c6052c1568ea91c3603ec0da92db027204ec755832109be3a6c22792d30f8631e48f1825b073a1a84134821b1d5e1794177453b8a5a19920bec19b053a015c03e8ea702fa3a0c0b1814b1d52386c07d81b525b604ec75584bd088a15442df81c58b0214ea0bec19b0396015c0e2844508863aac74d817d1c3603ec0db84e702751b0671b81571bfd09fe00180eb0d661a9413f43a7853a1b0213fc27f1fd6055c79f427f81b203ac14e924104fe1c941d38f5102ae401a392ced102ae3c0a1bdc29d03963a0c1ad81a5064e0dea359c7250d651cb61d683ab0c411c9600180eb0d4a1c920e2c07d053e0d6c0e2472b81d61a92392cf5302ae403238cc45722c51c5e095852d03251ade02086b68d7b0a1c35e40099e06002480347158e2a034c0708f1e8e2b3c0c06b90388e1f086c10f8e4b237a3ab2386cf4d01a63b42360c1cb06b60c9c360825e8e1711948b14709860245b2381c6a51ea91bfe02e81b501991bf60db81388df7086c90446f9864e0e721bdc37b04bd1bde2f586648deb0a1433246f18a561992037c2ad037211d2032c127025a03fc8b6403981d6453a004c0390011000e0018ff500ca39e40af901680cb0194067901702ae1a947ac4065a0e6426c14e92b91e1e405c0c183a720ae45cc861400f836a0174032400984e6003a001c009000601bc378803682ab05541e546f184463fcc03d829700ae404406f819b02ae058c0a58f55215e3ebc07d81b5027604e496d84df064242c4855844f0f86478c10290b3038e45cc82946cb802a453a343c68706bd1b1623386cc8d5b0e840684337866e0ccc310406f800601f40e586ad04de0354111806e8d5b000c3568ef704461b140af92b91c551ab603e8003052e015c00486cb01be066c378822302c6052c0ab8f211dca3b440da80fb027204ec96d832109be3c8c1ce86ad1e391bc6365800300124ae40af86f08de7118c06846f18336037c03e829700ae088c0b1814b02ae3aa470d8dff036a03ec09c813b25b60c8426f8eab073a1ab474d46ef8af21b0a1d3c273074d1bb629583d080073fbc001906e8dd3139c06846e188ae12222f3c5e70cc91b7e1d084d701a11b661d083c68dab00ac1e446c58d8a3faa368c1d103f11b3e31586648d9b0aec2e646cb8006088c362469f86421a7a362c003052a002436280db0d8d1b2625883ca8d8f01f40ac8f4d00ae05940a7903b1f1206d407d813902764b6c19084df207a0e7481981a70d5b478c35641fd83a207f2362c003039601f43628f0304de035403746c5a57238da360c1610d991af621780a28d6f033c8a746b5836a01ca345c2950d16096a356c44f0f8509760138105063607f2001c00304ba08a484891732095000e806800302be39721f1c3a10795000e80680df25723c1c0c1826f052a01f4356800300dd0e9e01d81c9011a4a4412d425d845e39720aac3a7074a1882007c1c90626096c0f4867b0d99002612e800f001242ec7fa909b1e1e0a7c1ad81a50396097c367921b202e060c0b84009801e0974004901102aa057c73641559e1640447f9818302aa0f8c82944c58cb215521f1d1732165055614b821d01aa00ec13b86ac8087010c8a7400984ba0a5c00780090642072c0aa8ef704de0f8c12d415583960a5c0aa83e38d9a49c4111820482c349c41ce415584be096c1ad826f1e29003e12e92b902aa42ec0078ff482ab4ae401b825d257200240aa8e8302be407a0aac1cb052e0c840aa82251c560d6c20a825f18f21bca0aac1cb00fa0a5c02b8321073a1afc36191e318f2131412f825b06b609a41358e2b1fd63fb406d81550292067c79f8f7d0f8603ec1f1817f0386058429b8ffb25b63ff21f1c0fb23960f8c1a0c13b0c96)))) (q (q (ReplayFast.packedGroup 6 0x4532688c1cf03f106ce0d9812c9a1f0e841f04d0d8a064662685c2a3064e1a9a684cd091a16226c0f288a89a1707840f188bc9a13220444981e711050bb617685a505e533862948ce08b8f073410c45c58b8a032c2e34d078096027a682c4f709f6340e27f8c129a0301148a74c8f81d6323a103c585040d33b602e8ced07d20fb47e54cff8a560de267ec3e51d651e163c2855899f7157c3324cf9a1e20fcc8864cf78a5a1c3a679c5230a4233c6295849306f133be7198e3907ca38d2676c05d00b6385c426c3e51c39131e299806100ba016c30b860f02f213bc263884c8d0315fc25144778d0211da675c5b50b0d33a687883f52221339e1f483ef21f933961f783ed22311aa60e586a899c73a8c1f38e9699c316943324cdf80b60964062805f00b6007c9c98cdd806a0b1266dcea7083a37aa66cd02b07da40b266bd10d07ee444266ac61b0c2213b2669c62f22693346295870e8bff17fc7f481851e0117fe0c381811de9132630285ff0991333e319866c999b169c04e843c9997332c6f88dd7030637ba665cccb1bba06147134ccb830e06046ed481583ce15f2404c815101133262b58574998f12448c94cc587da0fcc7b14cc39bfa0f946fd4ca980ba016c654481588e62052660ce171977052c7194cb987da3f1a65bc01f00220f2a65ac64706c532ce08984a69963124424f4caf8c92202a656c1531c1932a66528ca902ae32ae0a58dec99530174652805b194f38340a38df0994b057c0ac814f1e51328e257866499430314059848d0b46122264fd1130b0a447a262c671098a1e6a64dc64906c53266093831e9017017c02e8301067d1ffe3ff83bb1015324e02e805b192638740a58e389927057c0a78f8a991f091403a4c8d838e081e1528206991714b41c14c89808a46ea643d16122c5321615b93968423075c1084c8389320ec43104c8181fe005c181812498db18bc8a44c578326070462ac0fd235130b625b85c30b3d2426616810f02262422616c8bd02222a8a43fc05d0276008406648738926192c31048518776210e2b68574903f14a42b2480f877215d2406c5010ffb0eec39847f58cc61f1e0c98191008e028a32ac56b0aea108432a87428f830c1408d831c8f7315b439d85b10b3d1ede0af81650ab113062d3809d05190d363dc87d511c602fc05e80bb0f8e1fd43db87c1069a0e242e784c106ea16d41958fc4869b0d341b187d5135e164a3fac7d50696203c40687f50ad60204042876d0aea077c14785a707721ff23fac7d50f8e0d2c40787f50e7a1d7c05e80bb0712205e1c682bd0bad13063ea89af017e02f42e487b9069a1f1c011821111c602ec012864701a20e2440b865306ea3e7c841907920fa16b42608850902f021404190711fe20d6c84047c7935e205c4d7886b10e6020404288770ade1f1c39d876d0aea077c14785a70772210a3e3c87310ee15bc32187c7040616743e5c5b90b111f162c98362869b1f544d785910faa26bc1a680bd004608443ea89af11c61f2c1aa87b70f8202fc05e87c50b9216b47ef832b2131204e34987608feb16b440947cb903e0d2c3e5434d90fe205c1a687c68f731f543fa834b068e1ee43f08b718102021416c81f10511261630f916c90c31c7439384ca8fab1f5441348079f8a0c9c7d447d5900e1f544c28b7104aa21825b8cb7111c602f405d8085071230b2623c111094130b6836832b1f592ed631382fd06ea07725c4d08706563f2a5c2cf9b065641225bec1e30af92dde2f6839296eb15ac312913296e72dcc77384191dc52dce20d841d1f952dc605e802304312dbe7e0832b20fd2dae7bc815f1c152d7e177839296bb3f2c0a78e909653146439c4a0b8a4e282a58bd1270cdd1e0e1ba878295c70ef42ba4adf8cae127a25ac6570969299629784389417168c50546e78b6e1b9a4d7c081010a0b844d747a38102020c3d14a338a4a14543874a1b9e86060c7614a0b810e020423f843893ef15b42bb499d810a26744fb8183030a3d124fbc99d0102021476381811df5270e05e80bb010e0e2400547a38a52064a3cfc79f0222043c3f4479f8f3e044c3d144a1892213dc25047178102008400980830e2e063a4e0c4b70d0a17524d7c5a505191d8e3b184b6935712dc2db85749353078c3b6499d810202140418eef1fc6061c79b498b8b8616823fdc3750ff526161ba8806922b49cc33741dd86d20772452c1f1051d223e452888f1e8e061477e48a5914a3f92483c0d90725240e246843891eb198c0c948e3804202ec09c48d1817e02c424647038e061e2239fc73f093d229679c81871de1223e0c081831d95217e119820890bb0aac0e68233245d216e02580a290b326741dc898a8d0f16e434187951051077612a868683b7076c0ee8620907f1ccc2ab4839839a08dc917470188920e6c1eb8701081120be80d81831fed20b615181ad24a120ae20c841f1e2920a631d866e904b1194197427d84fa073c1304823904639f411390749047088c1178e628f231e443b943a78a52145424983a6904315b42bd48118836106476647bf8bae1e96342877a8013166c004479d87ee0fcc7e64793821246a23c7ce250b36386a0ddc295058606ec961425b852a0724135825a8f1b135c231832e8f170a1c3c3c0e701451e0e12a85af214d1e0615683888eef1ddc1c9477fa24e) (ReplayFast.packedGroup 6 0x158a816c615230540ae1d08342a03f15b42cf49a189222682698c3731a61405e3199198a0233f348b647bf8b5e1efc39b500d80d2393a6a4c5ad1a91401e2d486649ab71cf46ad4d19877634627fec3d51fa91c7e31e871f0cd934ae69585d69ff714cc40f4ff98172152256fc49115bd09b62d6826c9fef120423c80cc9feb14b41e84ff3839e461a7f8c34f1aff0d4c5304d339a6635fa7f7c5af08e645da7f6c3c106f13fae02883c91fd300ac0fc471f8e3e132a7f1c29901c6474a7e6c1ed03e600b26c5c5a30879347e1de8d951a3d35e62d7826c84e335e4542426d8c4a09b434191971b161d7c2d885d704d61682136c26d0ebe1cf43a889f704e216823a9c7530b4119d607185d3053619d27e3c651225e27da58bc697099512d658b875c894b12d42524fbb8a2e0d7256fc3bb0a122b7a7dac6930ed93ebe1a38b12926f079449b4f5580d23d545be475b8c161d0a338c75b0ce13eb62d7866d1f5349bc4fb4fa38a5e39b268ec23706c509d66ac8bc484db15b42eb826d04ea34742d04c2f8a6a30ba33dc6250cf53e862d785a09f3f15b48994f9b8432091a6a1cd430b4315b42d04f7d86da283a13dc36d03ce205413d86690e893dce1a38b389ec711cc4068d5a931712dc2b6898a9eb31c1c1ff4f558e86182c1ff4f538e5a03427a8c6251b153d366b5857c974712445d14f4789d613b423185449e8b06440c9804702553cfe24888609e7302e42a34f3781921222794c7610bad050e0a185569b571ccc3ca8daa9e4712643104f2188aa373a78fc401076a10ca78ec75d0ba93c5608691909b5718f429a8daa9e1f19643b34f078b3a1d72781c2bf12fd34161db91748f4b3acc3d2919c9a0745bc27449038102021c05880bf1205144668185010a2234146024d039a06141c7814d039a062ff2781c4f518693c0609d83389dfb15bc2d685a08aa718e48cc454f8a6a2aaa2a6c54d21be154c812454d8a9e15348104efba04643742a890e4832b020c04081949def0d1c1a8895c9deb18e431b8aec9aff45bc6e78d7f09dd3bc61a9834715f536266c4843a9dcf0ecc0164ee3868e206a667c5af199d3ace2da85d49d5f11940684d398a1a34e2755c1bf1b193aa629a919e9d4f0f546724e83837e46323bfd1970c7616d429a877e9ae3124c6b84e7d827213ba73cd0f722160fa47594e6d8b461b3a715c36d1155389e0f381e5127135c628b8d709c4b011c70dc0e7013d382e1a98a849bf70d4c54448a986de0db44544ddb88da15526e9d12f0ca124de0f389369ba30d3c52a4c218b7230826e6c3b91b35372e1dd8adf90a22b7c3a14dc9892230c26e3c1e703ca24c26e2c36d03ce457a6d5c66d1b5615526e1c5b90c7619b26e0c1570aad36fe3c486e50d26180e18a86030aed062604581889b5b149c6d646058c0a0c526cacd950e8536f629a866c9b7715bc2dc8d489b730b9c1c6473f8c4e1cfa6dbc6270972195c6964db585ce17ca6d9d17f072536c63248da49acf189c6b34daf8222129a6d6c47f0ac136ae23585ab0bdd36a602480a69b4f18541b14da58b1a0d8a33dc56d135507a633d81e89b4704346ca4d9d8e861d1433b86571b3a0c526d0c5b91515367630284a49b3715d489787369b2b195c2534d378e6234da1d8c3b10ae1195623686549b270d244654d9186e60e326c7c4910e0532c61de8cb09b1b14d48c643dd875211741ee4d8b8ada49a2616c56d185936269c98455087923e60df88f89b0f03241c34d8580524e4a6c1c53518511b1e29583c30d8d1d4e3a98693108536063118625159d35fe06481389afb0d9c5ab4d7b8b7231326bcc34915dd2cb61a38b2c9aef0b641484d75893200b269dc029003204aa460cd3b118135c632384e89adf087c2c44d6d8a4e11fc2b24d6b8cae1d0a6b4c61b0c2213a26b3c50b1a71359664193929ac715ac4d54d5f88e61e126aec7511ab71d7c2ea4d598c7616d43364d3d83be34f26abc2d90725355661185b5183935461b1865b0c8e1472634c5af0b7231a260fc5af0b72307a6a7c5af15a5353624d86209a9703ec19f4d4987aa161a6a3c3bb22e935162d791289a87170c3cc866e9a7f16d44144d3d857a0a4269dc36706de23a269cc6831a6f1dd439b4d3591860dac53d4d1d8e9615da675c7750ca129ae535836b116533a6239874699cf13e4600415382a63472470c36706de2382569c5b915a529e61b3836f11b9230653c836b1181315e2948c5684bb03ec12e4ce58c7633aa32ac3b90ca920b602b882c99bf03b43524ccd88d63392642cce719d105ce0d3817290e718b443946a3889a1a8a350c2a10d4128de2978ccc8d7b06d4642469f85720862263c0e90d79030e0bd802923fa03249c981b10015007e00e80c304ce006c06091a92446017402d817901e603d403082c1003e03149c982c50892337c02f8239052e131c0038549097a068c0058a370d3e0e22699c45f1b9d1b7e23186de9a630af41c84d2f83ce09ea696c113094134ae15e83929a531d7c2eb4d27839a0852692c61f067d348e11992c49a43071c10f820491e32d241b588f09a3f0ef44104d1d994a387c0a38e0299f314941e84153994a054c0ae8dec99cb0fb467c469d99ae3ad434e8eb899af339466b4d1b98420ef45fb4d198afa345e40985d69a2b071c151820482fb03940be4d138082)) (q (ReplayFast.packedGroup 6 0x19f6027838287a714b41bc439b96a60dd457a4253856a099a0e1c457065d06ce2c6865a82e305c40c281811dfd05c677981871fcd05b67678f4b03063cf20a6c14d14c207844f5414d83ca078c4e4409390de1f7c0f387f28003475c00084b1012604be0a5815f02c6387a07bc62d0ead024e00091d70a4a12c42b480930a4a12c42b4856308b218b47bd4093881a002c35e8cdd072502360ed82608003055c0af852523ae06cc51980010ad215942a58093011a37b2049ce010dbe37f4221805901a601e489f92db1bde009c00a802901e2066c0e186b10d5e476c33e867902da03dc8f4809281ef0a4c134825323d502368eb812f195500068eb8a330002059c8f740019466343c8eb800102be37f2000c0d30366152c8eb8a331e4e066c0e186b10cfa35848ed83d306e6057c000855d1bea0532000cc911c0a10342278dff073610240b78171000203dc0ee808c87a7034c0d9854b23ae28cc793819b03861ac48ed83d31bee37cc2ae814d07de0524797414d9c0605346f64df79e6203d40b743d380b2034c0d9854b23ae28cc793819b03861ac48ed86af0112070403c8df51be63d84488817107a60ddc33c4df5946614942ae81b707a2125c09d4df38366152c8eb8df302be38126f9c05901a6066c0e186af00f2113c33c829302be37e414c82a3053e37dc6f98df503aa08ec9174f279e4e0e3c02e81b51b4e04ec1be8021002a00a47fb83c89ef7477c1c9419f833e3dea061c0c301e5477e332842b23e906ce8f891df036610ac32f85250962158c22c862d072647d637b80ef091506ce29291d7030647c4258856302fe18b40d980f30cc947c68eb8a3323e147ce05a80c90915477e2928569096214548eb91f09e8300548ef4def9e7a3d041f68deea3e3061c0c191ef82be32ac89f8deea3d709846fa51e9882e0f228f2c1b7027d47860ab8caa9e4f3c9c0a48dee995732946554eef80fa01ec77741bb839209ac0dd51df80520f228ebcd0123a703ac1c9508380fa0a5413591d2a0db41b42cd90829df703b403a454d8a9a3bea89fc103227d4756020812a8d9704fc09e80b50d9547360fb820923930c04026831aa38f14d48e2c1bf11e5470e95c8246a37f169414551b781f604f26d3c1b5027d1a0639483b50d0134ae6d3916c9a5318948cc85fb24d1247e0909190923b187c30a84ea923716bc6ad89f691ef16d4695481786e61d7c40b48a788de0ee4409c5d5102615d2377c3271a2a1bbc1ab45a1912223dc8d0891f123616d48db82bd05b2229c48c891d0b4234a28dbc38d06e634fc3cc91b712312396698874e8b431d442d0825511c934ae3b6873d0ebe34aa1bdc37b0b0d3f8e22281ad1fc546f62de8798a36f16d42b585b70b7a46be342857519ca0f942ea51ad9a7e49bc3b651ab85a209228d2c0e3088a474a8d1c5af0c660e3c1b9874f0f321a146954361a3a20d826aecd5d0b3d340e8ac8d02931718944c54785837e0dac3c246f18b461bc28cfc47319253e961f490f89dc70ca41938fa48fe33b8c3f8519b8c96202a8cac61d0c220cfa211c2f90845360639e87510eda16840ef825105151da631d87688a33191c28c45818a66160221bc6291b0110d621b8663086934561938d14a327189434142df85be0b3c066518982221c0a8c3c04f09c6049a28cc51906b946160f8916ca2eb0c1418d517183be15f23c8c7910e6d45ae1a983551295172e05b80b90b9545a606380c90b95459e0418081032545966428eb89de304d427690c109d535368508d4c81cb03940514dd197723bc46e8515b8c3a184419e4c418c6631028a9c04f025530c66188c4aa27702cc0628488a1ef12641d94f238c963c8a834d0691d72088484a4989a1ee2622898c535232942761aa9059869e257282ac25504f1096612c913b02653c4685585f49e1b021c8984f059e0a4274788827320b13c16782826b04ee3c32782cf0504de4152131c2a904c5451695f8192a2870aa41304f37816a3cda89fc1af027544f606392c8a27747748f0826f04ad073e0e78264a2730d2c89bc35114d144ce0d78103027144c61d1802c93f30db41b389f88b03112c2c0512f85c20a2c1c891298566099a892c02b004e46a48fb80c922474e4c005511f86f2445e30f831aa2170cfc19d81b502753fe605a8ff8a20b11fc3a05103856e48ba87bc35306aa251a860c46322c505d60ba8190a17f18a4343434186020d0419c4e7b9cf642fc1f490c0a1cb1c6438585f4a1bf0e84858509ba1362572861c33f020f041c31050bb816e02d41c24d4d8c963532859c117005942c618183050059428618390a0a15f138426a8620a15702dc05c85ce9827144c60950a1861200b284dc37512dd423e15c922e9b432d641ba8afa986314d46184c138a12143c6094a8d9b422a325c3cb8b0b722e1a846c64b09360c24310508990523162532c09d14c926265488351131141fe57d834b131141ee5a4837515d541e64118ef7128d41be324906ea0eb14a4367507381fe0404310506f86120cea82bc0fd032530062848c00980b14246024e179c2e454a7e5c47f0ad1385e0e2840b22b1300627e8c00980b13f46024cb99f9632e470b50538dee0e4a274c4ed0dfa13a2825c56d101d40f62948664a07710ac2b44c418c7a18ec6204387816e02d41c350399496079c56a50338a52) (q (ReplayFast.packedGroup 6 0x16140de891288133cf476482271e6a375a203c19b1d8108ae05c83ed0dad042e21f8029002a10242038399082e0f2476640f982063afc078802701f208ac90d841508ce042a20ac5cf01f1042e76b817306b6042a130c4e71d5d08ae07c813502063afc0d280d11d8a015c03d8299005216fc1158ed704c2110c2208ecf1da2139c18c4261805203e40818ebf034a01ec14c80d11d8a015c09a85bf0042006c06f843f019a08ac76b86dd1da611d40768ec91bae089416585d10b9908ae227870b1d9d04d600d802101be033c07080cd08b63b4a07cc01b0042037c76d80f9019e038438280cc8217099c76340f99db6040c75f81a501a23b1402b807b053203e43e1925123c6492c08584bd1e5e3b3c2c283d7001a199a085ceb101a23b1402b81031d7e01ec14c81a501f21f0c8f180290de63b3c2c283271a16348479e82271d863b2406c8dd681f30414081802908a6111c2288ed71da63b3c08583e081a3399419a8ecb0036008406f80d1019e03840668ed308b611647588eda81a3009c91780d11d9e01640818ebf1cca0cd476581a5064201ec14c81351db608ac76984430f8603e4013841504a63b1a115c1031d7e399419083351d9603447678027245e04d476d801b0042037c22d8ec1019a03b40af8dd6826b086c02c81a500f60a6400d8021004e037c22887c301f219fc09a8ed30e0a03340778ec11d9208ac134841504c23b1a382ced308b23ac209acf311ec1034673283351d9604d40148eaf01a23b6c2318eb0853f3b6411b8ec28533009c149870504321c141498027245e20b47648299053d39960138218905b08ec76c429f9d960a7c76047059d8a0a747638293052f009c13341af88c24e4a0b2c1651bad037e7a18dd701be3b3c06480b51cca453a070c0e11d81037e06f8ed31ec2037c76980b50e09037e76c8f431bae3b047c68ec5197e32f44168ec9052e037c0d7482d819202d406382450bda0bbc246912d23e506be7a18dd705fe3b0c7608f8d1d8a052c75e81b5035e06dc8288ecb1d7e3b5c938807b105a40fe227903f1d9d41467c68ec5036a3b2c1938d20a07f114c2258edb1da20ea43854fe783b6099a7c6cec11f1a057c7988dd69fc3032405a848c9f53037c7604f8d9f1a3e667a18dd69f1b02d403a4f8582c63b027bdd2091bad05060da81409a2b345475e4f4382be3b02798c23d1db134560a58ec0991b00648a746d7a29e375a083c105020d1b360dc85488cf3016c07580cc853f0cd414dc14b1d790a5603e829f24a1075602c844100fe03841f283eb052a3b3476a8ed7006e3b240ea86cd24a219e4938829a8d9b06640ce819b1d7a3afc26d810302750a6e3c68ecf22e63b0c36b829b19123d0a14dc1d5043608f414d8ec51db634541658ecb0ba21b1214ac07f1db20f9476680371d92075476080e1088601640d087c30cf2478c36680b91a0107561498295052e3b1c76281d5047a48ba366cec107ca3b3476c80371d92011407086d7237645cc10d823d05363b0c7628edb1a2a0a5c1658ecb0ba21b32382c3e51a023b3210ec21d1e62161438291e319193dc66478ec885370a6c7b0c3ed1bad3d0e1f28ecc9cc70e647318ecc8d5301f43544f3d843a089476c8ec31bae3cf417f8ed29e7b3b641f691731bad0a6e14d85d30436038c11e82431d8a3b0c2c28c8d24e21b6c1654f3581b2087c7614f318b0a0e5c22883d69e5f139c758c66b1dad1fd62d187f49d273ac474983ed21e93ac61f283e91d613c9e8b6919119eb01340934b9386ce2d2253fca7f06a62e4a64ec66f0c66422264bcc97193a053c67a4c9782be052c64b4df58b4a0b746fa4eff95e60dd45a844d389ba134c3104ee193c60dd44fa4e3b9dfe085a656ccad1c76053c7c64cad82ca32b276ecedd04e609ac7704edd9dba09bc7cc4eff8b8e093a77ccef91146044c44d4ef9821e04444e84ef38a5e10ca771c15f029e3e12408c8111ecd10767718f71083a3b4a771c41f08323b42733c465211e00ac0684d1b9a3631c2732c01922c5398e02292089cab0e8c1e54b6fa0a208b4731490b9dc62dba45fc90b022622fa721c97f037e2222653c9471b8e2602652cca523c2329a4cec3ed07ca3a5a3f0cfdb029640fa3edc2e7049d1f4609081948f9b1f443f083690f99065629681948f5b0204041818f0f5a1f6c4ce48a58102021445247d186ce0db43e84e3981c606ea3f1c3530fc5389e09d833c985b18946164e038b4e44d25b8cb710fa9378e324835c9437286c79a45ff9df23f840c28f4282db17fc0b64de19bc2380c6ef826b1bc5380e13782731c891e3e3c78e1290ef39542cd8e649067124c28a84ec8fb71f6c43b8255106537866f08e4304ee399a6ffc14b1c6937f62d286ce9bef374c4214df583e20a2a6f9c3710d0537be4a88ac303c6275a6f6ce27147607844d94d618bda1662213c42701d211542454d4da3da15d2487c90f022623121b2c2f904aa0d9269bcfa90e9d0b6e16d82908a7718b429d4d0f83c627da675c2b7042132ae312915c99230da482a47318e6233aa4f5ce4d07de418236ac0170da91b7e02380a68d7b3534016428d876e34da02aca11179a09545a9405380a6015206dc0db01be038c71c405580aa016470c40e58cc60a3201fc03f01c91ac689183a30015141e42885071ba51abe51985250a2a) (ReplayFast.packedGroup 6 0x140c398482d8c461e248cc86930bf6203a3adc75b2241204e29a84c48feb191c7dd47cb85ca0e4a3e1c53506ea49d23bbc63523311c1664783928df7189c38146f98a360f42379c6e31a8d17662948777071d123e337848f0bb11ba6313918883d307a434646e7a3021332371cd6b0ae91b761b887888daf149c7e541ab83564422355c5770dce199a354c6a918fa16e463f46a98b5e16d463d46a78ade1f2a15dc2bf05751a8e2b58d59237a3392350c5af1ab6210a25ac4b50ba906162da81848d1f143c28484fd17f919fe2958382807b00f476e8ede8ce713b407d84e889c7013c25884e30255199e17c83670629015e19e833f056e015a304c2470c070adc10c45dfa05a45b22dfc51b0cb5151e0f3873d0dc6180a2a1c3bb07722f7a273d1b30ce5047e08f84b11dcd12f62ef866488eb136c8f24467844a15c48be801702491176450836911b9098622f826088b7018486f444b88961146748841b1d1d112e1168227209109de5b98fc88113112c2288990807b022476e8f9704ee3eaa018c031007600f47234453802e009c0934451876e2162227c04f02a9112e1dd8858889322fc088810f1549111602581548887112c20144418326011c0c8441584aa3bf2204c1011ae9101e02380a087af18bc85891230c410f0e5b78227043e394a1c5c6090c1e45221b2cdd30af90d7e015826485ff16943fa42c3804e00540fc42bb8b6a345c4d442b988e2175215ac52b1cd90ac62d1912a855335ec627429f9572253c4ea89a915750a6e1e18cfe8533472438442978b4e0a4214ac3010e1246441c6833b009a217a130c3a3272508ae2928568844b00a400c8124843b0874088811311850876486810f154d081e08881131175075e495810f15b107560ea8f2d02b238720eac147029e38020e5cc2b0a6a31120decc2f189106ee0dd8f8f029e38f20ddc15f029638820d7c0c7245d06ae74983f31d3d06862d285a7091506162b58812826b135c231813482e703bc8a3412f825e32b20b7c2f906de079c1b282551a5e061418a416595ae0e120b0c25505fa0dd41b4835e82b70ed48b8414586d229ca09ac1b90a8d042e0fa81230639040e074809e81ff169c53240f9986219b2078d16d063e03fc023818d014214ac0934005888a035c20d816f0d56486c0a2868f0806001404740e18362063a06fd16f08690346245807b229100360068f98819f4734691405980c20334012916280af075c917400d801a3b62022c0eb00e9003668a8059097a003476982ff00ae3b0c76d8f851daa137c6478efb0a863b3c764823d1d9a0874762400d9d82003406f8045033646a475f4045808a3dc202cc00d01be04ea022c0451d9e3b0400680df0276137c0b18ed4808b3b040ea8ed1001a0f94766805b008a3c34221805901c2037c65f8cbd07d63b548b98c8902763b0c10d84e109aa420c0ed8ec680af033c76c805701da3e6202bcec90bc2116c02b8ed50b9a3ea414982bb056a0ae47658ec71d8a0c9c111839d24e21b6c161826b1d860bfc0b240578bc2116c2468ec91f52157476b8ec1207e06840688ec500ae088c2e482bb056a3b2c763832702c20a52068c2b90b91033e76c81ab1f3101ee24585270919003e28d858e801b3b0414d829901e200a40818ebf00f6003c068800d1db60abc15d82b505723b247658ec71d8a3ea41ad8057019e3b3c1308ed7035e3b440b9844b2401033e007800d1db60abc76482b91d8a088c15d8ecb056a3b1c37c800f001a3b6c15c8ec500ae040c75f82af1d923ea406880cb00f60a64014927124a2112409a400d819e1afc007800d1d920aac76282ad1d960aa476380f91d9e0c9c35040cf82063afc007800d1d920ab476582a91d8e0d6c1558ec50396032c14c802918f2097c2cd8134801b0034762810b1bae08bc0818ebf001e0adc76582b11d8e0d6c0678fa903760a7a067c1031d7e003c0068ec5056e3b2c1588ec706b6042c6eb822f057a033a085c1031d7e003c0068ec5056e3b2c1588ec706b602dc00a86fb1f520af40dd8ec3046a033e1c5896e801b003c05b8015001a086c1128f7a801b3ea40678ed708a6034402b81031d7e01ec14c925124961f0c8f180df01f23b3c2c282070d4e003419083d7097a04fa07cc00f0196056a067c02901f2111c2288ed3019e3b3a07cc0571f52034400781031d7e01ec14c80290f86478c07c8ecb01a2040c75f807b001e032c01486e91d9e161468540f981960acc76381cb040e1ba476740d18206101c75f40cf89ce0f82007c00f019e056c76740cf837a3b6c08580210036037c00780cd019e03e476580d11d8a040c75f807b053216142288ec103361a9c1908388837b003c07c92191d9504d69c98ed08217003c014810b22c63b3a085c02101be003c0688ec51e7a3b2433c810a801f0344762800f026a10247674135801e086c0688ec5026a0a5c763843f0172015c0818ebf00f60a64231845d08ca3b5c7688edb034e4cfc0a286a31cc6042e1138dd6801f03447628135052e3b1c21f805702063afc03d8299001e3b3c231845d08ca3b5c7688edb034e166c99f81450215003e0078ed3002a08aa007c135052e3b1c21f80b901f23b2c0688ec502063afc14c802108ae003c22c8ecf1db63b5c2c281a70d5104d60688103026a3b6c0c78ec11d8a038476984571d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fda405c011214120260088db2900700447e6406f802201ba3ffc01122fd1fc60089154819b0044066402d802200b22d9c0110b6517ce12085f28fbb079c35547cfa3e6207a3e4c5a70d9d1ed600c91588f67142c37447a98f5227da3d7c5a7013a0a3a3d4cc910e891e9e1b48d7a8f43004480844e795c635ac65844518b46452a0eac3c10cfd041e008811d216503064df835312a5017e07d813a80bb041c09d405b88a2379200ec47303a9004602e805b025e004400e851b1942017a00dd1cf06c5004600e8011195e20dc0608ebd1d81004600d8011025632a2247c3e9210d0fbe2b78d488167053c7ca40619c46057c7c8401f9c22052c717401d80c202cc00f801d0c5a14b43328ec10182006c00884c7067346a40c941778f16065a030c01d00bf017402d812f195212c4030401d803a017402d801b002232a4097812b0a3e466c65b8cc1069e1ffa00ec0b300ba016c02f801d19520484062c51f025d007602f88531d8220dc00e82e710fa0af402e805b003600441c78ca9025e0dcc09584b10c7a01842358e91091d0186660806100b6324c67683e507e637fa02fcec1106e0074173887d057a017c02e80c50fe20ce41f783730a663a4427340c5818a212465b8cc1077621b2062c0b31d8220dc00e82e7018a0e9c0908c2b108902ce7608837003a0b9c062805d00b6006c00880b302ee21f46548127025e145442b8c2b233d05de00e883702ee02cc8cd8ec105ce031402e805b003600446548127025e1454615834f101105de008801b02ed0c961a98abc8167004400d80b302ef049465440b39952017c02e832506721c241b981df01663b0441b801d05ce21f443691ad10e902ce060801b064a00740bb880b0c623b04384824103be144c00880b31d8220dc00e82d9013e017402d86510eea1cf43d387a116d63e440c18eea8f43016c261c14f029638fa192c3251aea007441b8ec105b20d3c3d087cf100613fc1b89198864b006c0088127003a20dc76082d90fba1ebc429881b06e23b0c322813100c2017c02e805b025e12c46608ced1c1a15740af81bb1c22386464a887910da130c1928f9e803b218c3e487a9003a017402d87b3233636f200ec8630f92017402d87b3069e1ed4384919b025e0074292851e8f67218c3d987c89943007c650827f2275366e2b58d9a8f530d3c3da47a78f4e1db43d44ced80c2017402d8ced197239b47e847b386a61eca422c857003e017402d81d508e611b443e86f110893b0e02e805b1b793b061c9883690c70d54431472f8e5e0c7275fc1210d6e187c1e94e9f82421adc30f83d0803b20dc00f8011003a3a7c3864ebd8f020e3a758c22d044e413a74fc393050a07e2749c5a30e193a462da88749d1b0fa481a475384aa1d4a736c3f31c311bce1dd856b0de5399630f8cf89cc704841e9472f8c3e0de214bc09d052d0fbe030805f00ba0fbc3974e538242445c1e94d8f8c4e363a6a6c56b092219041dd8d4c9c8b15ac1ea85750eca3392404c809192538861118e449c1b018402e805b1c1a37be1f48f869983017402d8ee3198137b619483271f4d375e2928560995b32b48404dd38ad636542bd4dbd8a4204ba6ccc5ad0ba935ee3128d62915322a44ec8371117905be39d874523a219a433b816e9aeb18dc31c8802933b267475a8fa52219356e028803286b30d641ad9017199b1aa4874460da0e2089c73842b3856618324cecccd133a3a8a110c56b0441286e78385d68b3f167c2ea45ffa1d2436c2cd90a4830f37b46f74181943617fc0c381811dd934d62a78ab681c70dfc1c7400981c60022648c6691921022e045800c9a5f43f488883e5223108d611a92a29a4b052c80c4d2181760e1266ac64b09da335430b861f0d7901fe3128627183501e603e807900fe3c2a5b9c5b306f11af679186bc84ef2dcc13b8ee5083e3f5a68bd045206e161480742218b6e16ec2de857b07f608842c5448583be46b20d4c353151d069624285f283470d4c566419f833e068c0ce81a91fc9067e0cf819b034a3e0a0cfc19f1ef134560a781471bf1342e79581591c29341e0f8831e99ff06c403b4cbf8ad607942bd459f8832167a216d19d085a3bf265ed1012152166c8794cad86563f0a44fc367113d327e0068f5704de3d6a63ecc9f212d2c5658a84f70a162c8258acb0909fe2c52624c1b5071e44f2617d1f7031d30ae077848c980b187c24a84971f9a1ada5fec3bd1b2a2b8a5f1c4391a0e10ca5b7c56b101d2376040828888072dbc46e43998732100a5b7c3751191243e249875481a7243c088810f15510246069809095af43fc818855121f529ce4598353120117de23f85f694cb08ec967828893032a241a8898093530d4c561460d8c2a183430c861f1fcd23ae69a836706de23aa0a0c36f06d629ba082c10502810426084817a8de318b437849918a6a11b45f1496f8c6637da353c63b0d4d24ae31e8dbc92271f4438b46f98a4a1be21c5c52707150a061408ff2921b14ac7f64259a40e0962461c2e1237d22fe03c8eee8d5f124c35748a19b3245bc00546758b4a44ba184c3092185111e223867484bb005412e47e38fc620f242fc513180921661d083ab06f11cc6026918a87df184c69241ab83563a4c1f783eb07ce3a420d5c1ab0e620fd41f88e9c8e6343ac1fb8e8c835706ac8764503877a) (ReplayFast.packedGroup 6 0x7bc42242d18bca04846ad8e528523371c65381e3139909461a78af7069e094457a86351a0a4662128c34f052209c412883a715d62bd431a850715e509461a782d104a23cac5788aeb15ea18d468642518a060b441a7827103e22be457a8635085a25bc12887ae8a070d3c2818f2b0eee2bd2281c2d1069e09c40f882dd052e18cc5858b23164a140c580496f95e22bac579850315d10b461a7827105a20ed44b78af2999f16bc3df8d45199e3f8c2ea4ee7983a2dbc5ee4d9988e636625a3ca0506d22d1a148c291069e2bda59bc1f1163b169416e828a8c6f0aac10c42919dea0a4432887750e7a3bd43118271069e2bac5768af5092215bc98682f522da077c3b68af2866718bc81e42d18666398a148c271069e3c9c29686370ca21dd439e862d0c9a0ccc09083d307a20ed4815852110fa0a44168884315e50b463bd85bd0eea1cf458e8b3707aa3b9c5b782c105622c12148cb3510862cf2145c28b05220b448e14175827a05d409f4f278c6e19443ba834f0c4634143414ee7967a2d0c58e8ea78ad63a9a47cc8f917751ece30f87b2884718a4211454786da151a067c2e1019d3a7e1b48ee688a311fc22848538a5a3a7a199c7d110a501fe311807e820b0ccc082490d892a243208fc4ab023d34e61808f26834f188c69c4005834e0012067c241019d1bbe10f86ee87df19041f74f5b86da278a7a1c1bf15e1360e09087d11e86360a4ffc04f00c923a68db9175027922ae455837106d223a2455c9ff06d622aa67bc12119ed2d26503836916912dae0908b6b1fe92826464837113c523ce504837111e5341656d836b11912d56509836916a930a66828c289eaf2d1c1b588ee85b7169c04b82da851f0ee45ee4267808e010453282468137169c0f88d07230a0c0c166806501360a44133828e859b1ebc14b8267859a099a7a1c853121a3cd26bec3bb15f92d6e1dd83b916b5056e0ad8e5282c305845894d21817a3482571c513202d24be30f890d0f6523963e88f350782394a443cd7510060c7a3d9c3031aea0a6c41b470388d61d1a31cc5af0ebe1e5447285d68bfb188c3c486930d061dd432885fb0bfa18e43d98aeb15c61c0c08888ca8f6718e42fe8b0f0f66235224bc61f092e12543d048819102221c1b8892e9263251c1b6893094f714a482b81c094033df454449dd940229ec1b489dc96cf35f45474a5f86a6297a0b0cc23145a05845b34f0b83721e026c1c52907260e3c79a82d905ca00a400c80a323ee064a67cced30f0f0a0c3c349cb827a46dc24b8cf89163369c1c7489b9396226c1b488b098873c2c4e44ae5837e156217bc2f715c929e66c18c4294d729e45354f3da59e0932775ce3b049918de31a863682a305442fa4ecb9dd62222508c8fb06e228422e3c0491d950ade173824f049a171c15b838c99ff33fc0d8812d825a0c6a79cc369169d27864f0836906ce27224f0c9e106da294a79ac9fb03e607b47964f3198920e3c0dc84ee9e5f29d418e811d081219ca53ac61f060a13a24fdd16d063e047441b49d993f629d41b489d89e5b20dc083831a9e572b6c1b489e29e470d3c4644cf5a2da0c6c1618cf490c70c0c4314f0d8032027a4e5c37106d6272a785c36d06e222ba77ecdf503e20b748d546378c6e18e458d4ed193fa3b42357ca33044a1aba13fc5a704fd3bee7fc85649de30d3c1a98a6699ab14fc66a4eed869e3bb2777c8371aea0c6a776c35312852d465078bc704aa2d425abca1506d22d5a775c37112613b9e1b8836d116122061b5836911013b961b88d8c9dbf0a4495c824e9dbb2ed45bf49fb86ce0db44fd4edb81720bc276cc3b310153b5e157824c9dab41cc0934ed3809201340cb4ed193b60da453b49fd86da0d9c4fe4a0186da0d9c500406f871e158c03785689d9f02d41774ecd86a6255a765c09f0e363c42764c64b1de13b1e25686649d8b21741c64ec3890611ec0664ec186a62a2a748ca0f06d22d425a9ca1106d22d4a6b5c3011e4e27d68be908c8af735ac2bd445d88ba0dac1b889f49cdb00ac00c81f897e310645f84e3f802a028a708c49309dd38361808709239a0cea6ffd1cd1b6524de49b894e9bd302d405c85449b7b02d479c40c18c9a0d540604db3867e0c0409d80fb063535d60918d74888b10cc2228438921f041c8c846af8d5e243a33ec67d07a1243e1e4890e9af744fc0c84d75823600b2374c4910dd135261a98aae86130c248854ced90061c2215cc5af057117de2d185f699ab149466a4cdb8a2a243a66ac5150ac533062948393071e1acc3c081b90362207c6b6819308821d0265bc09d0a5e064a658c5a319a532be12a8fa08bb31e8c2ec90329953149c6364ca1895e0c6a0edc1db04c926ae31289aa8ccf079c333472f85ca0b4c066437986f21cbc24b849503ea07bc0164c95a3e61592649c14f028e381a648cde1029e00f220cc277029e016e02d8cdb0832107c6f44c059d722dce0a78fdc8493102c6154039849600e41244b6b8242445a43ed2b9038121e62c7824e90eb207c06680e903811f3e0d887cf103e10bc47a486d83620642431c4530639029607380a4802300445b948578022335235ec0110d791cc6008873090a7004460245d98022176208fc011023d1026008840887af00441eb48498022487216fc01105bd21160088f0c906f0044858481b8022)) (q (ReplayFast.packedGroup 6 0x1a7267ec52b0782240c7774ca1980e39aa627c52106c61b3c30a8ca0986b12cc1e089031ae9301e2898c349803445c1cf443b8a5610ea07ac21f1cc100167258e0f1c5238b46ef8e4d01ea060c0024be5890e2672374ce9519fa3a82062cd7d1605005600a91a11ef61ba44318709002a03143dcc2e70c11031637487b91a5603125c1ce4f20ce0fb483148c3809e0f2a3dcc6e90e1200546f78393071e45b44ff85e90bda320430c870d0f72177c2ca47b98a3a099c293848f0f7221dc10f808919750ace461868b056645b2374c0150dd2468495149279d5e1a72403c3c503551dbe1a181aa8dd31ba46f78ca48dd300548d083170d6633d2346c47f0bd633ec7908cdc865345b41818608854b0134368429d853a0a9473942679aa60cba048d06d0652201c2cd8f9c805f00bc19583271f7d00be3b7907c802b00541338c0101221a346f786e90a3e3a3c01746e986c618543e5804322d9024613380910d1b099c5f2890704cd130e61283b717f1099e00a82671802396c1338ddd1aae005460083630c2a45b40ef86e880c3130c030448f891e1a32133cddd04ce00546038c011a1a313a374c8ab18b63bd44938b830dd23c326eec0151802377472c85991bba164c32d4ddd8a3e3774756d16d0c2a1f126eec51f1bba164c1b1861519e937760fa851f0a3a18bc2c983631936183c30a838b06360f1409380291bba3a961a1899c9d3b10644c94e9b88322c1274ccfe9079539c621e8dce9c6f348c8e0838c802b18bc00a864d0a3e217c71b8e711bde3a3c8b6831f0c32185430e80411da93a3e121904302963f72738cf7b1c6d39ae87e8eb922ca0fcc0e191189cd300a400c81269cbb019418f4b739d7243f41f991191fc204fc5b94e379c6e0054326885f1cb7147c72ccdef180938de6f380149c270ab48f9838899c73c2478c859b1e3532f66718cbd07d23e526f3c64d0b1d005600a8de71c260c7c032851f10be37bc0208c049c27241c00a80c5818a37be47483011e3d37ae22b8c2a9bcf00542c74de5945e3d345224be5863e01048e9920893df1cb48b08f52802b18bc00a8f7b13de326c32d83630c1e18548b6831b009a35440938029068637745f283c7133918363068ce29bbb33ec1c98285194d1836113860d2132166c84849ef802a164a117c22f045a089c82348779c9239341f28e468d1b1a3472f47b98c42022477147a183fe052c0bc478f8f7227da346ce5907ca396a310c227091f123c1f983ed2109123e247908a8ab737946f583e51bcd110e73a83e51ced093643b8e5c820b0934301838c8123090c017c31f0082019200ac62f1d5a1f2c00a8c9b0cb60d8c6ab85c511d2183c30a916d063607cc02181cf024e00a41e58343133a33ec2d4842519c6057c0a78f90802b39c4756826704360c2c7d28015038615741c7839323ba09041698245047627bc8b68709063e01941c48105003200bc0238d5323e64e4c20b809102be053c6f78ee281230404048868906ae0e5e3c7814b065638ba048c68d0e2206ec31083970296024470782731c250e5e71a8e37072e110a080ce691d32166c74740158f963e7c3528ead04ce3e7c22982651f4a194c3e581010026005400c8299008e01343d086190c12156c1c74dd9829e376465c455b85a623a41a182671bba16a4386855b07b639ac0af814f1dc60fcc7c54e6b883206ec1718d530b9a32ec1f28e9b1d4a166c7354cbb997632e2171ce9d05c638726eec527086a45642b24dd987e60fa47e846219bb2052c6ee46098c120e32080c2670c5e027c0938065060a04048be82410c423e9e12c838c9f4b3e641e58029024e3e7e8e7831e9f33013c028831e9d5b14746a88e71a39e177a671cead1ce2166c75d4c85990a338a4d3c4fd134d1ab62b0869d08c61ab242ac4fd10a9386e2d48e1b08693e5e1f6911a9f2b4454883859b21590a9e16382a707ca0b027c7c043229e048c18f4f8d8b5e12d27c3c7cb013d3e16258877787821dda61ac50f09fa30d2468c48711a23df629584970cfe0f441e0811b0f661e827bdd28d25460c7a7bcd11d218a174c88c4f71a39e164a5afc0cb01722d7a640cd23082245b4640831e9bff1c24180837f1bfd36ce38483010c920df41bf92311b653d8630e83b29eb704447a64b6596ca09545134f4d877636544284f398c7a36ea795c255145d2fee2368bfa9e4f30ac1c94d538196354a3a9ca2518161d4c5b14f1fa2da0c6c026914c9e1b23dc61c4ef5983a23dc60b4b83987e2e0c1b586e899cf46b460e4c3399ce140427a8c3299cf339c6074ecf87763d346a34dc79936192418082990e120a540fc837f046e36ca6d6c78d076525d644a836b12e927fe4ff831e9ab7189c25b85b7077615d4300873e8f0b11cc3c2426785b2341c0f8826700c934361dd8627115612dc39f85b70c0215d2493c92311ee249a653c393071e1e041568ece97cb164c1b18615071633d25d1c23722052c2e2b58bfc960336641f78be495ef1cf43a888431e3e407a578c47f1c2e36b2574c5af0b722cfa51bcf5b14a9120604f84810ad127363b68bcc825b01dc09644078172101a4b7cf0d086924be5d18b94908b0dd46a247af9e7228323bbc7b30635094628982508a0f24bc18d415b82b61792128c34f04a20d544ae45038a4613a2216c6150a4629d207fca3701fe) (q (ReplayFast.packedGroup 6 0xf120ccc29d0c5e066400082b31ca614748d08393071e0b5c6d982170d1a15940dc91fa8567000428f85211b061f440908ebf07a607041bc86171da64414378870d02a315943c5859502a20e4214ec2b30d660a741cb81c3077e0b9c41285f4877f39b41a143978566000432d8e5310be459214ec19900020acc32d8e5310be0b2438685a30e1245b41819165038643f43ed885f01120f0c14e84110be90a7673390688333000429685290a3a468415986b3053a000429685290d1e198c73681988567468414e83930d6617b4736876e853b1c24474812e84ef24d449d8f4d127d014630b849500a21bc41e4406d9fb60fcc7e7403192ce0ee44af40159d020f947424001802a00047c787cb1ef5003e1b1865b0c2a12c418d4001802a0acc018852500021c248b6831f0faa186418181230e1a3bbc00783c10b521ee40008709063e00548b6800f0962177c30c86150c3e23a414e85950786269c602400f8062000400a916d00da09dc12385250c321c3412585e90c3e003c3aa4091872e053c0af8f891f02166c7c9406d872609dc00a8031000245b430f87550a4a1864386831f02460acc18182650e1223a431783bf07c20ac425e85e9014e0f0c4ce8319065e3a7410a8d530bfe01b4193809087c30acc0008709194d0efe3468ca6853b18bc6408ceb071909de000916d06061c24301838e8143053c13b8be8800300048d082b30002005401880a1189e01442928feb09020a72050c031014238dc00080150a4a18bc1df87550c26185c24a91830b2a0d0c735899d134e1bdc41143bf800200c41598015014218bc71b80790a3600cc1df8e6d0b2a267475785f4877f39b422883db1c6e01e466e80f70bd23a92050c001002a00c4159919100660284258829d23423faa14ec5a315e1028601882b32322005408d8301053218bc0508755231e184c30b861b052a0c246ff81cd046e125c4f783be814300048d080150062146c00082b30c5e473473685950686267403cc68d0725000615983e10faa0054018807900a20a74292841f0f963df405085a90e1a04cc00081fe883f0a742928feb0b260374386842b0d590f8600a8079056600c414e918f0a4a163c06e870d207616a214ec5250962464418d87d50c323e1414e4079802a00c415980790eaa0f843ea8497194e0f863aa86132306186c30b8525223e0c5c08d81230c5e0c240e685b313de163c1dfd1650a262152133c60d06963a6a03cc26711d201e403042b5a36a3b12133c079002a00c4292911f02360e3c1bf813b00c101e600a800f006100ce38d839280630acc00a862f00661c248b6831f0c320c0c3ea81231dde01e401884b1074212cc386826720a61a72133c5e9072500c6019916d0c32005403c86f105661c243ea830304ca187c01885df0706301c331826722ca0ad441285ee856b3cdc22b880884cf00cc38482b322da0c0c13280790062177c3dc8594842b10644af4031802a0c7c091916d0c321bc405383030e121f5477783950c3a187c474849d0c5e0c2c29084af0c9a468469586cf0bce08542f4838d04ce0ecc2008621006237646f089331272195449e4079802a00cc8b68303063e048c15987090faa3bbc30c807909660f0414ec5a90e1901e6019870900f2177c6038b73006601e42ef858e83d743f475c83f3223101e600a803322da0c0c18f812305661c243ea8eef0c3a186430f88e90c5e12bc3328079056a3e1c2d484350632071e6ec8cef053a32ea059c22d044e02ca018c48f1bb221dc2ad821f038e00c40f586b90d7615e42c18357065632e470e841f077d0b8e70d8392856b00cc6ef429d8296213470c4079890e3c9c2128457076500ce46891a111a200540198521180e0b2437882b31fd601e401985211af906660cc89270bdd06661f0916480f31654019c8d1006616346d882b68067234415980150066196c8c1860f0c2a39b415a831b0686048c1e48b77035500ce46882b3002a18bc01983630c1e185418d84b1095e19947368ea50bd60e4a019c2b31cda0d0c46882b316ee005462786530c5e0a9c03c801703a212ac01940799cda313c15382b507b607e46e38013009223a4693848f039e37641c985e30ba21504234807903321ffa03cc54100f2014c374855b00b60a742c082e301ae264423b48d1802a33f46868c071bde23442c78ca11d7240ac66b4def99fa343415985971afa40ac2cb8c0705861a747f0813b1809343667e8f710cb533f615980150c5e148468681f303da0e4c12083631936184c30786150c222dc418d8eef095e19942d484b11bde33f470d4def838610941d94d0d802a14841598b5f1e4e164c62783630c2a0c6c09181f900563a92310c48f0446188473b8e7b07ca39d2627c051096200ca159c0151aae313c384916d063e0acc47486190606085468685251952164c69583c3134e0e4c60284b1071e384c2b2878d133934368b68303063e048c384834d1dde377c2ef85971afa40ac1e08d0c9bbf3ab42904ddd8a8206ea00fc21f00d2007a627c6b3002a313c6ab862f0b2603743ab8285072533f618c899c934f144c4d34c4f83ea07bc00a8d570d66164c67e808706323bbc1d18d7d189e169c5f24cfd99fa0e4a6bec65b1941313e29091b9189d33f600a8d570b2607d40f7828510ba3374627865b194240ac67e8d0d890e) (ReplayFast.packedGroup 6 0x48b7852b1d2618bc091811b012e458c64381ef16bd025e29583c11cda0f6415a80a9012e0342167c52b03a2000418f916d024612743d983d91e4e0ad621985a705c507460e887d4820b0734007852b1d260004249862f16e23df47c284dd19e6046c0828731062e1cb2082d16d0606163c08282d3059d073600781cd069a141c0e6834d001e14ac74981cd0236165c15a8fe10272165c03042b58d3a3e144ce424988163c9a0e8c5a712050736007852b1d2600045b88f7d1f0a33cc08d81cd03da200c2c7810505a60b944ce8fe1228e04e44248e110c2243da0e6cb711efa3e14000849322da187418187b30b1e0ecc08282491339003e000800f0e120c0432581cd03b2326c78f833f046e0ad20e6c001001e192c180829923221c2431781cd0e5a074486085231daa3c7c8a841d18602192c317872d0926046c0e88c8687133b1419d41cd839a163c0e68487001e0e248c8406d87260e3c653878103ea02ec41b401b80da08b4113904c801f003c000864706c6073400d85928657191c3e2401b8656003c000864700350cae00780010c8e0d8c0e6859303b2218c30482d90b5214c4367400f839a121c1c9800f05a60cac1e181f30482148c1f440ff8a46019400c90c122c603fc275432b8726003c5b8832b000210440f681f31dde0eb41d081cd0482121c317828309a6137c18b817088230e4c00782d3039a0f0e2c782ce86570734243832b04ce07342c7432b839a121c2c7832b06360e264ce84270d390cae0078393039a163c00082d9090e18bc30a8a75133a12b480342cfa2da092c181821884cf0f144ce406d9c9a087c72f400f801e1602018d16d07860c0c208400f8726073424380011902165c007831f06361c6c1a68d41006245bc24b849d059e07d438a883709be0f642e482668063003c18f81cd06360c1430a83930002124c3178389093613a41428ec6801f07342cb83931902121c00084b30c2a0c0c18b834d1aea0f0c2ad83a1001e0a0c8498eb521f2137c036832b006112ce0e683930246046c2cb8487000218bc8b684b3092e07bc643872d074213741414497883e125a259c1cd072618bc1c4849b09661bd22c0c1cd02db148c609816c8af30c7c2b4c1ed0b1e04122adc11b092613a4258838889373fac1c441cd800218bc0e6864703b236942ad83011a723c7c24d80568ab7073400086471b4a07641c982e119ea1f5430f8305098e12f400c8e6d1931131e6a9838e897b0b843ff91631e610736000839305ce0b840e68709232212561808cf50c9618bc24982a4839b0e4c24a81cd0a621c341e285e9090112561c9849501923af224ac39305ce0bac17087d505ae03346248495194905c66498170893b3e6422d4495892a0e3a24bce6d22c512561c982e705c20b5c17587d5019a312464081cd014a18bc6e791dd025e109c257870d097a17a4133c267042a02444d641cd87263cdc75e419d8c960cfc0e6885710721cb4872419ba2c606aa0bcd16f0cc2183c30b855d23ce13bc899819281e7066c0ce80f323b205e2164ccf718260b22237c46f0903148c141441d8a521bdc20e881e88b315a42b180ef0dee1164245416d8b3205b2237c4931cc5115e1538d6101b911468b784e90052340a214cd3300520f6a213c4b1230d08461558210883f032c05c82ee883b14fc29e87fe87eb43741f990cc87d31a7436c828287c332148b243918722005600a83e907e6435202dc05b0202264a1c8d0cb1cfe0fb4863417180da388a0b6c48707c100360b68ccb07d205c4006839103063cea1f0c3c503d50f466628f6707d23daa1e4c3f307da42f21dfccc31c010e5e20e88111ec90e467a483e91e950e262ca8be4850707ac0bbc17707ea0fc475a41779d2e0fdc87c40ff819201ca007c00f08da11cc4ca400f936e11bc4c740018002003c483831e8003003c000811d251a1f2c8a7404b8e120e22007c00102ee14bc1c7800f06360e5c0c8400f8002012c1c88177077e147408e83c9022e0e3c1c982ad0f46003c3248c9b06fe090440d80ff1bfd003e000800f00960e440bb83bf0a3a04741e4838f07260ab41e8828301ce0bbc12083630c1e0e2483a83d383721f3a1e8c00102ee14bc1c7928903250f261c783930f4614bc4fd916d0c3e186430e9075072e064c2638431085236b42b243bf8fa23e147294177800205dc1df83930a520c7c67c81c0877f000408e839102ee0e3c1c98529077e1e1c0c981b122890efe1c7839322da186483a878b11ea0e5e0d8879282ef0004025851d0a5a048418d86190e1a394c7cc817707250e4602580010a4214a41c9838f0a3e048448f92b70321012e02585df0cb6003c7b843799fb21e7470f404b80021764603804b02a10ce63e881210eed0ace31b824e8333379452741519d72057c82140f79fc200a4213833880a3115c793404b8b1e003e0cc800100a2012c7cc800f078a0f2c8d08393071e3e8c01583a319ba36cc301400f853a1f44090800f0bca3e1418d858d1fd618646fe404b8002147c290804b0fa23e12025c1210a5a06448d08f4100963fac8fb868a809714b409081c10096468436a86b70c3219d407b910502a101460cc800100a2460c30786151f460c6c09083c480a3066400082b306f20484429805107a10de60cc885f078a0b2474942b38332000414ec52d0a5e)))) (q (q (ReplayFast.packedGroup 6 0xc0c8a182f5023a0af416982e5047600c41e78deb093a0f641d484d709be17341c78373021a03c40c680a30d9e0244019803508e62d7201acc5b1dc60402019c105006600d402883bb181102460bb805700f202420bbc05702ee02460488c6082ef18941dd8b63144a077460740ff98c60eec60840f1886a03c407f8ad702ee2ba474d417782ee2e242a881ba82ef3b8c71940ff81fe041623985db0ec21d9c34a86590f6e0ff207fc0350a86014452140f1886a0294050807980f228f463387a716f5029621a841917d502861dc83bb17b100c68b6861500020c7c30f803080f331a47a6875280af2c345978f4d1665014660c8edd18e500d659c8b431e9a2c4a019ca4d145a3d348ab4031871e1ad427781b9012d001630a861f1826148c2818deb093a163c0f540038002000c5948005006200cc3648050806700c4002861922da000c0008b2901fe00cc01a8fa68063001430c916d0002000c594803103e2014635980568063000c002861922da0c6c0198fa70002183c007916f006200148b7861922da0c6c026800100062ca401a80f11d32115a01ac10500ad00c666a8073106500161c980050006000431780310c960c043848f1f10ba0cfa018c5150a4a336c028903b0cc900161c9803505c2000c173800500021f540e6838f19ea0c5c3c08c49194900160008003006a0b843ea81cd071e18bc15880a505ae0b9c594916d009633fc30f8615189214fc798821123ba24748b7849d09e201e40028031042a10641a78996800b02942f180a1003e01a400281ba81430224440821500b6154c0504035872600040018b29006a05dc0f8859903ea32a431782850eae0e3c709826707d2137c030417787261f540bb81b506360c141c782ad05de074605a8139194906d6000800305a600d41c7824103a2384c40d81b51949074651981d1078a149c2b2853f0f010746141899d09be32920bbc0350faa000c000831702ee33d40e6c5150a4a01ba0bbc0030faa00d40bb83171e3e090403040358726000c0e68ca9006a0004594862f00a216641e28031011240bc0af8e96839b329c01ac0350651066603f819903ba2da44768f5b170105de000862f0a2a3df4028c5150a4a116201ac2d30006000459483c280070004001860f0c320c6c8b6803502ee07641b184531e3e01443924177806a000c00081770d6603fe30c916d00663e9c07881cd06fe0b5c30c916d00661984307865f0c2e39b407f91cd19ba46c41ed8d03189e10f20e6c60f1c1905de001817700ad0676330865f00161ac47384177806a000c30c831b22da01343648f871f4e041612080dc81e3186418d916d009a07c47c382e704b236e201ac0030c320c6c8b6804d00020e4c6918cdd006a07642638d85024d00d6001861922da0e4c38d831b000200d48d089c30cc2183c32f8617001e10a4228916f0a4612c421e847b05c63e9a01ac0030c3245b401a81f100af166406e40358006270c30c831b22da01343078617000200cc65381ed001e10a4228916f0a4612c47778249054d003e00582c504b2348c01a4003800218bc001864703b20d8c007870923220a6418084531daa3c7c8ad805197460cfa007c003001e014435980010c8e36940ec805707260004323836303b2369467a861f069a0bac2f684c705c612f48b7896e812f3af41c940579f323a644ff4051800600040ec864706c6003c2c980571f4a014202bc7c903e2169c6bb82db01e1014600080030c8e0d8c2c9800f0002131c7938b710c8e0d8c1c9838f05a60b9412087810dfe0c7c8b691cb0372187c21a916f09dd000e00186b300a21c2400181ef001e169c36480010c960c0414c91910c5e025c0aa810508123c7c02b410581020414481409780a21c2400186c90b3207bc00785a703be000432583012322124c4398c350cfe025c2e284f1076210ec1c4871b0502440c4118cbd12ea26f469489c480070004028864b06020a648c88709001e18bc24a800305ce36e43788523229a0df40aa819d067e009411b90e507c1000e02880010c5e000c6b54105810e02c405f807b0869000e028858f0e1207b410d80010c960c0414c8321001e105c2958873076215c4012839507820eb47be82b509e20a541328f27087e0e4c67f82330006171465e4003861622ac00184050e221a2480b835681ff0c0467a4051872601440e6800f05ce0b843ea916f01fe0c7c18d871b093a074421a40ff80a20b84173800f039a041471280ff009a05dc0e8ce6d0e3105de8b78e99086903fe0e68001020a03fa028c1cd020a003c21681d100a20f8c18f831b03be12742bc85971a4e208c0bb841087c7126c2cb8497009a0f8c240449b8ad20ca20e8c08501021f5407281d0885b0734082800f1bd612b424d831f06361c6c182849d086a0ea4401842c8937003c08281cd1bd645bc24b871b009a126a256c0130102021c24dc3e30869125e00080ffa2da187c30a80fe885b166424041cd8726041400081cd08590b8e1708f310ffd073608281cd23420b84171831719e910b6216831a882310444d686331f8e4664449836b12e1109e20f8c2a8823271c4cf89b9137e1aa47b142e3800210b48b642cfa22a3e5c75d41cd820a07342c7852318263c7c60241cd885a0002082c00f000214ac74981cd020a07448b782cf012e0c6c24e8cf0812f) (ReplayFast.packedGroup 6 0xc5c257819d0062199201ec001063e45b40918615060600f40a88059016e086401c91830b1d0546097807300ef031c05a8178807b45b43e0831f02460a0c02c80b502724ae430c862f0c3e18540ed80b500ee000407580ed060622fc1c0819f0b9602dc10d82190072163c28b8dbd02da0e04770839b02a200f40a585b51a4a404c135900a82db05b40de8fc102964092141d16d06061f041418886852b137c21483b2850b02dc10c42838002094418f916d050612c41818123050a091c07f82190a2e02dc065848d065e071a142c00104a2187c14184b10606187409180a1038e03fc28b832f01963b6a050c4871bd60284615428389620e048db80730a2e137c7f0810085030fd4743427d8e3213ba13bc43504cf45bc0e3424d849a057c0a58e14849b3e0c0a78e30818b0e041c8848f1dfe100c1938f4319de33641dc80c4800718bc02c92b901d602dc00142498a3a148c3238da4847f191c33942158b1a3542109c62524d108461218d5081c30c6c30a861f0c5e329402c80d9046a02dc017808d01c2278a0fac0c7016a0bc20f5ceef121a029c243831b08ba00a42d9813922661bf405a8f8f039a116c26f839e839b0e046b8818d036b223c0cdcf231201063600683b522be3bfa006c381001a100c1c8417985e23e6a0bbc45d180e3c145028a39105a283a0b6c155029600f47d98fc51f7a1f4c2234155a02a40a42e9902082a306f44858b2a820b3f0c0a59026820336841c840ff8b1e0acc01c40f99b921bea078cc4101f1037606e800a81c3327c0a38ee91f6e09bc7d840dd8b8a05a4120823f01b9033e31286271831028620583b280b7294463f8b8d168a2ed461340598086453c020831e80073f9c14440018006241c000404b9f9e0f947ea40058e5a13b2001c39300021cac18f40018002000c00287090532012c3d1852907260e3c1bf837d228a039c3c380cd103614f440f404b800200143258003123e0c0414c87090096016439c8c9b0726090402d82e1019e17b474c833f09be0a9a02dc0050e120004001891f009601647b88c9a8097012c359804b000a4644000864b06020a64384862f00b61ce46d28209054a135419f405b800a000c48f8c130a4605442ca91a100970014000864b0006247c18082990c5e02843648155009602c405f80d100b602962c98c9a8097001414c83010002192c001891f0c5e02840aa86c9014a1cb42c98c9b0095028600280010006247c18082990e1218bc070802303f202843258155016202fc24680250a46066a070c00505320c04000864b0006247c317815523221c2407082a50412186c19f90af09ca463c02540e1800a0a6418080010c96000c48f862f02aa1c2479a872d009602868e78c9a8097148c2c783e0800b000c00080050bb20e4c1c7804b0c3247ec8b6853f1a46207c0bc8cdc8097000c0008005074e0e3c1c98b290f4618bc81e841d07a602840258ca9014a0b7c2cc83d91c26099a025c62f0f460e4c20e838f055a176417780ef01ce207c0e084d109b20a9402540a1800600141c9838f055a00041d387a31e6a1f2c0148499019a04e429e83d9103e13bc40d88490c220f1487b40058002000c00286190636048402c8cb501424614059c6b30b2502860008003000a186418d812100b245b44e1860f0c2e02846d28e6d1b4a00041c9838f1aa612f2050c0010006001430c831b0242016465a916d0726090465340598a460b22002c0050d6601645b8834c80b300040508005196a01642c940a1800a000c000862f0142004c01280b1017e2dc43e880d10b320f2c23740a181420e4a052c9fb03de07d479640a1800a0164001862f1c0605b42f282850a7501660018f3503e20b64015860880a311cc583404988322fb2018cc83086a16a2002c0050725007e07f83bb161a303c60686431a6d007600e857d0e761d0c8e8860b0cae0fe41fd847300a100160018001003e00c400282e705d6012418d811d1d32016465a85230c5e11bc1f086e10a5e1bda02cc01f0faa00141738e6d0006012418d810703a600c408e8e99000217b41c786b5025e18bc26981c68093007c00282e700061f5418b8e6d106e0124263805880db2d845818bf3176a287202cc7ff01c20e3a002c01f0062000c00080050636047402c8e99084e0cac02dc59908dd016618d800104360b4c1208cb51a46304c291827d212a301485a91330d6a3ffc10990e6800b007c3ea8031000a39b4036405182c205642534035965e2de46308783147500ce5218051167100762a1801d014100161828615000209041b180048063000c29681211ca63e6419c8787032d007e15e87d50006000431785e5063e45b44fd810d023a187c30a8303228600c417382d705d60844019849d07b20ea402c838f0dfe06e490c81b1123a0bfc2788cd30dc2028c00f803515ae016c13b80a5148216e45f840a5814a338c7a6844b143102965238a2b1616287a02dc2a900b6078c0598e4680b73b8c02d4035811200d40488419143902461dc83bb143100d601a8bf100ae024410180b30499024620c80c480af305c1db8bf2806b2d6c1dc83bb03c61ea45ee401f814a015c0508b85003e3a747a6899a80670b9c26382e28063000c8b68615063e045c3ea85e5000200141b18593000645b430a80010faa17944fd831f022e00141b1873909e2)) (q (ReplayFast.packedGroup 6 0x1494016851b165215242b1402d801a238c097800d0026008401e81270136003a006c00f01420034016918503e2341c59b8305025e01940238e6913fe01cc37e80b50192159c0d0807b1b12122a016c00d005a0c6c30a9183000200b418d8619001a003c31780d90562054c18f8da9070244cc1288da1036903660a98305000204e406380d8806304f40a9402d814239a4461800d006204bc0508e69005a003c23e800d1e3e46dc07d861f0c2a458c2744049984a07745b4403181420034018402d801a06ac0508e69001e43042b3400d81420034683810d230a186427880010702003c0168b29236e32a41268eff073603142b588f117fa3d5a016cd0703e227fc8c28619166e13c40008381001e147c654802d0092157c1c880a789be0932024c4f1005a0e041268475192a01ca016ceff1b4217f4478828d1ead0036007804906360c140068b29014d0036024831b060a0c7c0f681f3005a187430a86190c3e028400780010c5e147c6528139001a031c1e282b101b307d42c78eea801b44cc26f8139076602d404f800d19f610942144049801e012459491b7014200041c0824d000211742788eff1ab641ea062ceff073632ac061c56b0aea2dbc1dd8b8e8093000405083810092043427880011e3e0bd41288da103323172024c2510091028600780a10186399418d40c3801e028406189cb025d030e050800f025e335403940a1801e1454050831b060a029e09e8ca48143003c28d809b8a2a00041288381236e01266d0824c801f000400780b11a420164471824d0ff6209a01ec8e31949003e0008251001e46140f8861f0c321854001803d0092460c0534049801e341c0f8803d00ca011c8c286190c3e18540018b370136121c4ff8001060613c402481c7079e45bc1c0824d08323bfc1cd8f570c4a356c2b5868317be1d2467240498a3a137c03980c70432121c062403d801e461430c81f10c3e18540018b371a0e048c01e9183060603fa01ec00f1a0e46141818d750c3207c430f861500062cdc25880a11a0e048c25884af007a145c8c28001060a04f40e3861903e201241978c6d080d02868c281f10c3e2cdc30e84870142169c14540498702093477f8625038e0ea406f84190a823d5c0dd8061037a2994123839b057a1a0c3a387490ebe11cc5808048807b461418181f101fd003e0078001070200f4061831f0636186430a830501b2016495c8243016a0d7409c8c1301c1036630a80012306094405340c380020e0412880c300b201046898cdf01d60194121823501b206cc609802f15f5036612885cb1aa2304c7bc805a8187000412880310366029e60983811b423a1c0af9022806300c4097403d801e148c01e831f063608440f9830503be000408480a703a2027a053c249194a04e47f082490a3a137c09c916903ea11741c0800d031a0ed48af88f902aa00ca01ec00f0a4600f4020821100c900f600784530a3a148c3238001070200f40f98127081200a4053809f017245f41eb40a78c5e000429181270a3a191c061917d1da900f600082490a4600c4229851d0c8e45b44ff80650c3e0064023803d04ee09f40b9816d228d00f612484f108ba121c0e383dd0702093420c8eff1dc2356c1cd8bdf04da2f72018c45300023c7c039831700ed003e01880010702003c0d9803d063e0c6c60081f30c3e186430a8305106e0e840ea84e9014e04f460380e0807b003c08d803d2516472c080403d8246046c018800f0002036466f80c3007a07b440185b303aa04b201eccdf023618bc01e852b025b3cdc080c139025d036608d80010062003c128812d02020364097412d82460004018800f036618bc8b6812d0c3e186430a883700b203ac0ed81d5016a05dc08d81390c2a187c7a34101870204f437e81d91b420402096c11b00020e04128916d0c2a36946d0812f0dfa04062a68c4a801f000422e8031025a07b40f98eef0052003c48680a702023cdc09c8ca5026703b402c410180020c6c30a8da501b23294290802903be44cc96d84df0399003e09681ed03e63bbc0148031096212bc007928b014e027c8e585a3090604e41338432801f12bc09681ed03e63bbc01880010c5e003c66f80c30bce1bdc03080290272031c77540c3870202bc06181ff0266060c201400f825a07b40f98eef000200c4128800f01b3016406c82431e21003e2588317005200043178101038e0ea41d6800f09a614842c68060820312c41c0813d09be0764080412d80020e040188251063e45b43e08123096212bc30a88371b4a054402c92b901da02d46c58139025a3684128817903360ea448b8be91056067a0cdc19b033a0f940cfc82f1e25067680e814b1f7105e67de814b204105468b686151b4a0c7c25883030c3a186425784ab02460004317803d02a2389404f816d850a091a0a8c521070209446c58da1052a093201ec5e70dee093a018c03100b200f40f681f31dde090c00080b503be00a409c838108ba05440824031807a07b40f98eef005216cc018816d06360e7c30a83a1194a13a409e416d83da07cc2d9800107020c5c0978029000218bc09e8139018e03247f081f523960674775858f0c8e1cb411f4031807a00040f681f30062077c22e8381049a054677f839b0ad6084a018ceef0052077c1c0862f027a04e428b81eb09c203247f091cb2662) (q (ReplayFast.packedGroup 6 0x101438992e100ee30cc6ad4077879e2284014862f0c8e1cb403b8243062e39fc0ac8f5c80ef000482e825b217209140fa8e7f02723b8a00fc06d005e0234001800d1ca600ac025800107020eec03d807703be007c4fb810480ef054c000807707be4ae421a4077805200ac03b8e8b02723f140a4902880f7307c6aa402f80020e040368029005e06348b6824307223f8409c824c80f3434c863909f219241dc2cd85851799007e39e875f0e7647441dd801f02c204146cc8b9a805f0034001858f1ca601b4015804b06be14bc0008381075e03dc017864700f20e42017c00107020034729839104860c7c8db851d0d1e00ba03cc029004a00ac006824302ee3cba036c00d0056000c025800100ae0ed401f4057800200340018eff0056012c729907b077600fa025c1f1059900fe77f862507363b8466485b7003a189425b826d16a900765ab84b6800700fc1d08003001a394c000838102a6002c1d5802b011a0074025918503e20662025c38104ca434487485ff00ae0eec6aa401d80020314683810d0095000e006803f0742394c00083810756163c00e8d07021a012c0a9800b03e2461430a80031ca6177c053851c809741ec28480c2803b00fc1d0802b04ca0074025406799ca46f469f404b80020e04006808d0b1e394c06284870bbe077c121804b01fe00cc01a8b990a020a02025c063025d0076006808d007e054c1d08e530002163c0158265090e0e0400583cf0c5e13c4329878d0e5a0bd406280fb0096077c1218317025e007403180eb00d9018e5ab8b550b5a2d4a00ec381090e031403180fb09e20f3c26f801d1d2200cc01a81571abd00762438101003a1eba031cf5f1bf20fcc7ae404b8702394c07d831f021a019c7488033006a12dc23985bb0096018c1fe406780ce432c86780790aa2406a033c3bb16b60ee404881dd17b9016e83d817309ee03b201fc00d00020e0401f800b00b618bc0cd405b82da00fc046800d0002394c0c6831b021a016c033835d0c2618441d94067890e0e0427880c300f5016e00082510d52368403f8381031a434c8c2916d1a36016c242806682db00041c0803f00160034317816d03370a741e281211a0e401a0b6c487007e06348b6816d048606aa0c6c61f1ec105b6006858f0ca613c47298487007e0004014838102da0e44121898502ed05b60b680c321ee043430e831a807f00341d18e53075e00ac000803f031a46140f886190333185400180e0831b121c0c6403f890e00341d18e53075e00fc8c281f10c32185400181990a3a06aa0ccc3af085100fe2438199001a0e8c72983af005600041c08265033600fc1c88243063e060c11f91b7005d00fe0068e5300023b840d58245048600fc0c18f0483370664243800d0746394c1d7800100520e0432980c502ee0e420ccc3a3011a00041288da10702121c35490d921c60f94869418d870201ec062cee1018a0da45a64183863e08fc34740c39dfe41ec1cd83bb1b2a030a0bbc0590a3a02d46f48e7c82db3bfc83d81730de60e6a046c001070200340468153001605b4046870b001a02340a9846500560e8434f8e530b8a05dc6d2858d0c2a0c6c85585cf0d4a3b5a0bbc02b04a637d400082511b4200ac12983a1003211941c0809b2192427c85585cf0dc2028c15790cb1e2642e420d826f1441054e04383a91e6902360008381001a02340a9800b02db32c42e2406b97022cec522806b1835054e046800d0b8a054c7d1860f1b49054e0068001011a021c79a82510746394c6d085c50b460e042918c131b3e334a046c00d011a1714099c1b31b4a185418d8121049103b677f907b073605cc248856b0af6128a046c08d03e22c740c6408d800200340c1838102da002c0c6808d16d60f141f0813302a502365b5862f0bc2304c1e281ab02ee016418f916d016e02d405c81170c3e1854046813901d90636006818316d6121c40385cb00b1060e006818303e217942914183801a148c0908e530a5a42ac42d819682f33a445a48b551a3e2d1a07dc62501f505de0d5824302a503b601784870912178407683e0805f00040d581532572091411e8243005e3c144f1417395da0dd45a5407ba1c201ec86b416d88c2373a0aacae91679054e697815321f20fac878415387e20f9c88641519d1243841f690d6825f3a2c86983f321c504b62c78ccc813701cc04d8c1a821309446d08066820b339c61141019ea2457c10983bb0ad6307207fc6250f123d448af869307763b9a07dc6271ae62d9460b406d8f121c845cc8c2900d903ae109856d22be356c14740e1849e18dc125406797022cec63a82fd00cd028686680a12145037e03980d98eda208463d40a1898601cc5b2809b876e0eec5fa407387720eec5f0406b976a31d2033cb8103ba2912024c049145d012e810815f1d0900f62f985ee805b097409e400f837e2f0a006c001001a016405a806b070e00b40078e5d03e2090c32d8072801f003c006805901da08ac016c00d00b201ac0168e5d03e2003402c80b5000201ac0168e5d046a090c07680b9070e02dc075800f007a01cc59483630c2a0c6c73480671e22012a03dc3e521a1012e19785cd020a0e6c3f08d170296012a039ce5d007a0414032c2511b4100f612e8138805b003402c80ed001e14542928efa801b003c0068013004202ec05f803d024e) (ReplayFast.packedGroup 6 0x8dc2fb40cf83be084a01dc0630002000c364803a81373ed43c440958a1e1e12048c09500060c048c88709022e024406b87390002000c18080950e12464404886490d92247c08b80d7165236c40ef810d09e205e404d8c9a811b08d4046914e8137077c11b80ff06760dcc626809b0c4e17e40678c0b17b611b403d84b481371a0c3ca8d3f18a1024600186c9012a1c240ef891f00c6000404d802f0121035e3248363046e442a053c63d0c7630da00fc3d5003d025600186c900da1b7c04a80a70c960c0431780c30e1234e478f8235046627d412c87248187000c1808f1f067d025605381d900060004364845d00c6314c62c856b0129029e00180a70186031605087088187000c053864900da02be180811b2216347403240a78002018c03280030d92077c22e809118a618943418c410e920ee45fb8bf91b762f9a048cc530c4a0242050c64906023c7c68e833e812b189425b85b7101e2fa2048d15d01b100ee5eb8bcb00762f42031c0630d92000a047d1910236048c295891f0c960c040008ced0782362c384809f0b8e08dc046d0bb067501e6641844480b308dc384403580e600d4174805880e7027c073805880db4644001406b846608dc2f840658e12000a031c51300060c048b681df0002018c74891990c6a2f12031c0630bf618d45a9821280c719448cc87750e7a3a443b68b5280b715ac2c44059a1560692025c49303aa35d4668404999de33641f98e8c801f240450b8bc3175a003c772403f9c72175a01dcbd504da285a01cce8921a20fcc870400d801a3bec5f1402f805e285a01ac47f229639545f14033904a070c2f7402d89c23592006c40d04c21592004d28b19be453c004843901720f049c94009a516337c21e4003801a000c3178039006a0024158860f0c32369418d81210a3e1b5a004c001000600342948039001207c40ef81cf006a00b4019858d0b7e369430a831b021a00ec1c0803f049900ce1c082511b4200cc090887d00c900d6000800d000618bc01c8251165236841c080350b460ac4505847f001602bc79a840b2572071201ac00100062ca4004800d04a236841d381f1039e077c1c083c50136427c03b80350636043404d807f0212037c3a186570a12129a01ac1f303e214a41828317032200d40cb400980020e0400680030c5e00e4128916d0bca187c30c861519c20ac46d281db1b420024019c3c50a3e217c0504009801a000c294803922da18642f286151b4a01fc000862f04a23684158903d19c20bd430f838108520424024916d0c3e18bc30c861503b63694181831f023a179400082510ba2086c1e283bb20ba427c86480330bce17742f490cb0096002485c401d803a411201cc00d000614a401c800300b22ca4014800107020034294813d00c60c6c0cb861f05ea4ae437c805b00cb34546854063801a000c02c806300020e042948b29007e0434090916d03be00ec014813d0499018e001800d0a520164594803f024200a409e800107020bd4126805ba0f63bfc1cd81730c4e353202cc5c5000209441c08da1025900fe02c8cdf1df500ee83d8eff0776016a01cd1671e6900d605180b5235100ce0708039050a0162017c36916b100760a58fde802b032c6c34003801a000c79a80011226459c2978663114a0214009808d017e02c424483c7017a021c0118381018a458c10c807900b20052001c01d00063bf4000800d000604cc046801d04a236841c0802f076a00d403f806b006643a201ac29d076a048418d819105ea059c01f90e8805f00ac132800104a20e0472982151b4201ac025806d00ad0076001808d00020e04006862f0b1a007459b8251006a14bc2d1802f076a0ce41d183a100fe01ac00585e708720254680803b00672e1c02b8033149631ec5da8b40805f000c01a85a3001a14bc0158b37000202341328251003a16341c0862f1ca601ac02580570776365c2f38ef30752431c1c8802f0b0a08f483b405798423092025d0d3214e0eec03b4035801a000c59b8001011a094400e858d070218bc01a83b507460e841e2829d001604842f285e70636064412182f502ce00ec01fc03f18e216e463a403f970e056c017873b06c216e45aa403ba1b2438c1f68e8a806b09441c08e5300fe01ac03990d3005e00ce66485b90b6e2d5425b402f96a619ec63d401d800216340324003805602340008381001a000c128804b003a00cc1da833907420e9401f812d006a00ec0174033811a000c006801d00ae018a017c02f0065018e00083810056012c729835f00c600cc0178b51214d018e72980010702018c03d806d87764342031c001006b0e04874401f8ad6161c3b28576803b000c006802b011a012c1af8001070201b400f833901f600d40468003001a00ac025801f0b1e0e941d08339076a01b4000801d0077018c03d915f1ab6077c2788182803b0ed4015804b00020e041af90a70076077c2be873d0ebe16dc1218e8b0742436407d83ed0baa007201dc3a30016105c0bf830b0436417c0e48cd3086210ac78b90e301ae00ec047827303d101de6128f2b16d1007e0068e5300da000c015808d00960d7c000838101f6007c01ace91006600d425b868508e61754017c5af178d007e017800d02a60234001802b0096163c729806d06be105c00083950702007c869909f2192018c03d859b089a))))) (q (q (q (ReplayFast.packedGroup 6 0xb7476083250b72360209bcd570006193453f80030772144c6cd8ec082673d4455e407f8e921e5403f412f810a2372096c027060e083488541238002048c8d080f682473bc48d18324823f183c3604105883e4502062c551030d016606180c52351003e02c800f00b209c2046c10516e90166000834f011a01642868a5e80b3144c00080f702460d2455e811f00b23bc208fc845023d048e000808c80b3016429387370eea000c2d1847f1b6a16ac57b8324811b18cc04691988243088c3b4411f8e6e1dec34287750ea218cc7e385af0f7e3e842ea82291c71042e86b85852101042631281e70da5036e2398ae4811b023406d405980b20942080c53512210166000805881bb05bc4fb405986a601641a78a5680c70be417b40598c6601640ef83b90a260d9202cc0dd00b237ec031870900b229ac06e80590c9a040453f4105861a084a081c353150d0406289882c81bb1c24031c05900c64272032ceb307ca3392031c0590c9a000c6e8405980c6019402c87090181019603180dd00b21c24032835512920dbc445406586aa0192070c8b706d629b2032c10100b21c2406e806300ca0384081836f061e225c238891b1129040e384888306d62512080c0590e12037435980ae81c325441b7889081bb018c03280590e12069c06e40df8ad61a4c34c8d6f0ed903761aa835312a10166031805901ed036e529836b115d01b60f3821280c7018c0018ae301b601b454b836f1209036e032800300c6143448c836f158501b6031800315c622a4134821b00ca1cdc3bd87730d0a449c03680db0fda2b343f5810081b70dbc06e406d80c6000c57186b31151018e1a9806300ca000c0364063a02e018c1b7836711be019410d901700c60dbc2d087370efa19643bd85bb0eea1a4439e80da80c71cdc3b991270ef61a1480b80030436037c07080630fca1f9c54c82690203333c55e40e18e6e1dd400180e081bf1acc80b8003015d01e60f38d2880cb0d4c032870900f2040c06081010c660d54084895712921cdc3ba877b157a1d44342856d01be37da080c0650e1201e406080fb22d60d54285828d129101e6081864d02020d4c03c407f9ab212fc672407980ca1c2444d80650e1201e431184b9202e181c27f816302ba2a5445c818913a501e6032870901f601e445483531ace2a8a03cc0650e1203ec571807900fe0a34082410986aa13fc4a6410586a6018a081c0650d661c240578ae282030b6405587cb10f20b640be914f0512005c89440fb8a2a1aba07cc9d306e222e2032c00101ee019400180fb1fe23bc41a980f90c9e2af431c873d10860ed466d810081f703ec001806501563bc41a983731a8a2af207dc51301f504061a7835309fe296a07dc003202e0d3c1a98c4281f30d3c1a9850b14b10196359805900ca03de1aa8eec80cb000c7f8851300061cdc3ba873d00ca405a04fc9f9013d03b631e87c281d7046408f4035806a07f2035c63d10250196035904b00c9038639e904b1579037e2d7859e81bb246449282b91245036e5b7850d1bb611b41dc904b0a6a108438083f881b3081c25340d79b222452062ce3f18ad030e29487c6815f226c74f836f113d0286249870f0cfa08947648124813f05144eb409188461c72047c141117102361b78367118d01fe285807980f20dbc1b688a280f327441b888b680c7018c45a406b957a0dbc035406d8a1a2ada035ce2b157901960318d931169018e1b8836f139d0166000800e809713ec754403d8102063a01dc023004a15c201ac0030c5e1b42017d09d20fd006600182d0801f0d540019058801b042c8b681ef1ddd00164c58c24800700140078739000a000c64d862f000a003c323802f081e0004048852f1652459c79a8003060246443848035003202346d286c90b8a0d7c190806304360c2c11b8241067e0cec09b84df21760e140658293091a0124247800d01b60d5c3758689241a1b6c0af839d059639bc2e98e72806b369422783a301b900be0328003005e0284002402f800a0764007402d8a36463a007c005001e000c18091910e12045c06b400f800601b4017802d001d00be0028649015d00b60028003231e146c062400f800a192428e80c300b2378a006ce7b0792110a004c4f71b1d001604880010c5e0024297800d001e000c18091910e12192c08e81ed0076168c0169167121e1024291808d05921af43968079000a35a423d81370a8900b604885a30e120c04000847f01b200f48d3833a801f0034048800900c6000400186c923221c2408681df001e00b4288802f01f22e82016c5a32322045c384830106660364307910a801f2f5c50b8bcb17a22d645ea876d04aa1d2c7d0400d81222394004c03b0012003403280030602192c04885a300023c7c0618725234e01aa006c0090076000400186c900c6024403281f3001e1444006400f8b46149c01a400d80fe003a004c03b00c60004004806d107a000c3848123001a08cc10781ed0c9602442d183010d9218bc047804b1aea3e14761847b020610ec09b85cf190605a4392400d80061c240f6864b0122168c18086c9000218bc19d833f2176348409b809f011e012c7c2816508f600b421d400980da01940f980030d9200ec048852b0b46002423f8073001a10f2004c52b00061b240318c070a4200242a08c312082057c75b40d98466) (ReplayFast.packedGroup 6 0x219441880950f5500160328005234236c45dc4005800a000c0328011008e2d641b38a90808f00440028649008e2ca48c184f10a36000c0b181a915be3d341888a82808f0014008800316ce015c55e8a8704360194190804680af0c3c1b392ad02c22d3a023c0470e221a241ab404d8eda16d48d687690e761cf415191270ebe35642ea85d70a724692008c0050006019402680050022000c8c78b290a36026447588c1015e03840558373031a2b7c047404d9aae0622023c56d0b5e143c23988a703061a846ae8537073100466ab800500063b444ee809f0c7616d42398ad10969001604691a1011a00140328011039202346ab80110006019431291970b6202a402381d7021e23b44948caf1159011e0088065000628e431291970b62050455e8ad9195e29f2008c005011a02640468d57000a463c28d800300ca1894008821d0892464c2da863b0f121d2448a8693008d00468c7851b09e22ca40018d5b0c4a1e2434c8067028228b45148ea7144500160468065002201346d886b3000605dc02b8077000901360268d5701190136008800300ca189402691970b620174050811301532af456c8a7d195e277a050c077184e3e84612405d8c4a1e2437284b90cae000c02e8c130776129a023c76d008e016a026d18f09e200440018625009a1e243498d5b00ce0c4c7a8876d1839019e55e8aa7154a09b44e8404d8006013202ecaa916d2199c517404d809a356c31286830ebe017455e8aa1154e3664552405d8c4a1a0c3af81370ae6079c0be8a2b14523664512404d8c4a0f3433d8d631839011e18986ee806b0f441df4011802202340e6837f006a07643248c9b1b62011c1c982d9047616a40e581cf067d011e008808d006a073464d870506fe07646d88649231e18b4001804700ba013465282250685017609d805f22fa0282020c05d22fa04ea008c52b011a00d432481d9025a07341bf837d06e6326c8c78db100821f2c00880cd0d8e453c1c9823b038a046402f9161232a102c07583cf00ce3772020c08d006a36c40e681d906fe19240968c9b231e18b40018625008215c41a18393057a0914050805f096237740de8703038d0286652805d03fe055c0b5407180e2057c0ab8e0480e33d3c0ac8e3c809b121c0e340479e82138c09d8ca4806b02348d0803480830894486403580ca01c4078800302ba14ac05084f10b1e192c31683210d5217146ea89f502f6400462e867b185a3d441da840103be33c4233812510e6011c02080a904960cc431286830f2a1e2434c86a90b1e17146ea84930c5a000c0ed815b006a42dc6788047009a0d64792906b04e6280a078c0650c4a1a0c3ca80f080e30194316808d0c4a0c843c486830d321e540e886a90b8a03c432584930d8e163c6ea89f500e2038c8d440718b1e1714354917b2002453c01a82d91e7a130201ac6a90b8a3754001821b03b600d464e90b720d60d6c03890390d4e2e2a078c6a901e10746032815c839f186429d415b876a056a0e6c38f0119072e2968191a3b2017c0c841aba0de3c0204ccb290c92326c3158393071e1f2c07182d90476323c3978c5700b211e404c881f08be118c66e903d035610c40e591951db20cfa0e5c62b027645f419b41c9a3420e4c1c780e305b20b4c62b872f034a206c95c881f0d8a118c354858f059d004625484ab0021019e0e581bd0ad6019a0e2c1d90c9224344058d7b067d00460088099032d06d62b587dc834b0e3c3e5837f00b1059e0f3801e811b06640468b29033d02360cc86491b62000c0328625034a460c278851b036a1a0c3a48795125e06a47a885af02ce18ec3538829011a1bba0b3cb9b174e2a2c1dd811310a212440b341a9973a2f345d48abd0776044c0d441b597562e7c5e7819b17a506ae324862b0c36187c18441398a1211cc09c41a98922059c66441a58332067e5d78db1176605b45db419d8a1232ca0cdc64110a21d946dd419980ca2ee20c7c3b90eb62dba06ec1e701b9059e0b38742831b0c3c1b3836f235a239a070c8e101c106260c489df06d229f20c4c36d06ce280a0b6c47302d901ae239806a830711cc2aa8f0f0ba905f60368a2c82f3079c47b41778776056a0b7c5350d4502362b5808c82db18940b4c5b51381059e32b84a282cb49bc664416397262a020b0c473123505762e284870b1e1aa488d8bef17f631aa0adc62502b6358c525415b8c4a37146b18ad4829311cc0c24103857a1ea203ccffb0f21019608180010a26019403c835313a901e603c901706d229c20a0c1e7026f18946df41039c16000c1aa897c80f30db403c40db8ffa281a04ec3d520c9019603287090002077c28986330e6e3f1c3ba873d13990196032809d064a1acc8d18148813b355c032c0650c9a3b04081850d233a1dd439e8b6f14fe169c3bd86850c6a262406d809d026e06a416e8141052d04de239876d1a7a176a06dc64d1d82040c286919d0eea1cf45b78a7f0b4e262409b8a7301b606a416e8edf1d82040c28686350281036e286919d0efa196406d40659d8215ac28980650c9a262409b82dd0bee373453f40658a263b042b581a9233a1dd43bd873d0b7a1a140328cc882a70c0401080bb1a42389a09bc64d026e16520a4c3551d990516011801303f505060ef8fc7064904e63db83fe826f355c0018513026e169c39b87751bce)) (q (ReplayFast.packedGroup 6 0xd0419f803b00ad01260ec803d800219240a94011802219248c1800d0f46012428d80931652034406240118092001400681450162004c90480810042020c044812b002200f40548181045a332a008c00d002602240248005028a02c490480bf017a00940118c9b079600444d787cd245e458c03385ed011e021c00980250796020421a80fe81270d443f44089800a01ec0248005001a05140588013241202f401080230c92326c0ec8011135e48bc88580670c3217a429d80928093003400287ba801b192400691830a362ca400280110092027c04480af0d6601ea057cb29000a19248c1851b009213c406883bb093e1c8c2db8b7d053e32fc51a4089800a19240068b292306146c02480af013d01261808049232202240f78708813f0034002801101b601ec324836323061acc59489a109e207dc6e580d90a520e4c64785e90d9e027c10540d98776036439185b71992255440a893c81b719248c1851b000a2662068c49106a22aaa062c649230613c46ad8649230613c46e588c0815f0d4454f407b818a25f2006c00d00f64644384800103be0434324918309e22e547a683bb1ba62f32050c0a102ae052c430876a814312442ab87710e6a051c58b40958c7616d406f87610bae08a4090404d861e0132015c63b0b6a025447b401f8e7e18044d5400d803e001403d83012322003401583010c920764044409581be08a4794407b803e004403d86b3018901ee359800512f901762a786710c7618f455840558a6a18f456892748097351c110872280930c040248095063a0b0c88591b524620cf4063813a80930c043849191023a045c104910a803f01ec5d7807b003e00140248649230614741808cf5060219243158709232239b4951811d020e344410481d306760cfc26f90af234e095c11c82c1065a161402a4049815e076400f891f00f6028402e86492306001403484f10c4a012450888fb1d562e9a024c4f101b60ee41da876d0e761d0c3938659009601248e291c7029618ec068404989e21b0c024404b91de012c5c840498b4614ac6c5843308260c6402440db8afa1d0c305865907f6036c1ea804b11f5036e479915e81a30f54267405d8c92460c278800500ba26d42b5876d0e761d0c2ce865701a2266c1dd8f15094d03464da83010c9207644d1864107aa162c100910b02360b0c18e405d8c92460c278800500ba25e44c183bb01ba1db202ec005123e3b2c72181d90c92460c278800522be0ee41da86252326017439985a30a56156423583e507e6362c2198413063238d2057c01f014201ec00280af01a2036c5068bc1172e3c0c0348509077615f43a187450c1619741fd82311a3216145de40db81b62e7c28783bb0afa03763a18da32321036e287847300d2036c7aa83bb05762e6a06dca0701b60eec7ac40d1815e01ec002897f12f2261c067c3bb101a1c1c3998138815f01ec050801f015e28345e08d79177d02be00280af123e189428780cf01a21a6c47f81bf1b1a07645d540d18c4a11cc15f85db0ebe1cf46878df311f9033e50a8161142502be48f8ecb0c4a390c4bf89870a1e357a00fc0a100f6001400f80af018b0d4454240af9262251c4bc898302260eec6ce876c803f0764057835115062a2c31e8a8d003d02be00281d90c92460c27880af1262251c4bd89830c7a14d43b683d50e761d143938677099e13240a38314815f25fc1a88a8681530d4445940a183be1c2403d80050521025622980898112440c6a5910a81130cf419d81af00bd01ee000918f09e2326c00281f7012a00441c98c8f0bd217b400381d901120284054807a811300148c78c9b0726323c2f485ed000e07640fb893704163e8c044400783ee14742a0853b03fe0b1c10580c5000d02a627880a101c600140fb84db09be02a415e85e30bda1ffc234840106a22af43c792210f5229c2054c38d066a019a050c1e3043e07944ed8abd13a21a9c3fe874880f701ec716814f1efd027e55e81e7127d02560028c9b231e02bc1c98c8f0022024c050809f0129028605784f11ab62662049cc9b0bd2463c64780af000a07dc27886490c560764054809304160d44067820b008206dc69a80a1201102a664d85e9231e323c00281f70c5624dc10580a9019f328c65240a9800a326c64781f7126e082c0ec86490c56312402040a182be394204fc129030e34240f1822d037e3be46f8409586a204ca049c1871a1206fc312818703c607946c689d2811f087c2474089878a0224802815f1c8d01de7588e5080cf019c03b408da006089c716407b8296057c7074077845e388472040678452087c1168e5680bb36344c6405789aa0cda023c22510b1004664d8593000b000c032800500221fcc3f1883506ce21ec2b6804705b2033c09740478ada1fcc04987df0d56037408681130f6206544254011800a004400187cd1aae1c5c5354011800a02c40098011229e000c01086492306146c09580bd017602fc594887f19490046008819e806b08dc11d812e802336c43158005017e02f405d80b1004a00840098003231e458c8a784f100221e8c594851b024a21fc1e5879f02d6011c0688034808f02f405f85c9008e015c7a6807a80af3ccc0a78e08808f21c43ec8831036a2af2008cd57000a000c38b80050026000c6d880210c4a04943d68393057a00442d787628023) (q (ReplayFast.packedGroup 6 0x3c2c40f402f805e014a049d2b90d4a0702047c0051aa5015e95c805680670d8c307862b000a00cc1c08cc1072640f41e987808067146400280330a3216fc32d84f1065e023c03ec38f000a207c652824d0a6604340b9839b20f6124403e86811339023e2df8529257221f4946800300ad02366d281b30b1a0adc3098249229e1a9414d408991b216d446b402b972e022451286b30056302a044c005161a02241b68aa10006023a044c08d154218a460680891815024669f8d310bad023e1a5899a811b00045cb402b981a3044046802b1449023631282bb1336000c550836d0113079c04d402b981a0224015899a811316d4312863b0436000c0558aa106e624541b3803f181d021e5a2834b138d021621781a10e810206446810f129501f627a8cc680f301e45e8403f8e9e1e643428d431a6e00fc7c6407980022b540028347168100be001802e80e70d2c1a3894c80e312c48a94029804a40ac1a181c3005204f41bc400d8c4a0032033cded1959016e2da863f224e167469f832700b501965c189eb07ee0fac724405f89fa403202ec96d068e2562017c005005d015e0cb819301fa4752029c0051ba1011e0b28d58808313cc29a849112561c7c3ca879b0afe19640a184a0806b079c0f18a69000625b2019d1e5103d00b64ae813112f50096197834301723232009c0470685001e1b78100800b001c002883b0002001400380bf0162021c04080250042004c3f7835306a221bc3de8db1005a2ca40ec848d108e04ac1e5843502260e5c420402d800e004c058800506a621bc1a887bd229e36c44358c9b10ce02fc05e80bb109e21fc320802d03560dcc43480671a7d00b60408085006a08dc11d8c910fad001e003800500022ec2008c065132d001e0088005130200440038005003602cc64d40279cf21ba41f683f321dd006e0608026802300440028bb0802f14d4239801a8023355c003c011000a37ec00280110182001c00b81a50022005c00380051152405c01980fb0a1600b2019c00509fe352200bc011000e005c2ec8393071e038c27882d306e6206c03c402d86a62a8a00bc00511522b8a008c057000e00140088b29004d004602b801700ae00440028033004e001c016839301c60bac02c402d800e00b464d86490c560014484812901c60e4c647816b00823292019c057002207dc00285a300a62b3c5228c3d137e165463881e100660272029c5a3000e11fc29384170ba2152c64d805f07260e3c02e80e31f461ffc2f18c8f04c6064419681ff015a0b1c0798257087e014c150807d08ed017e00385a308fe149c6b68ff91c2e2f8c3da8072802300142c98c9b0b2607dc5678a45137e31c463b81e1057e16d4008810520d5017618c81c320563bca02bc057000e0174594807080bb015c02e8005174a2e640028a011b6e2a2202ec00500ae001c0168bca80af001c02b8b29000a314a02bd1a1000e001402b88a90132062202bc00700ae001402e8acf155e2a8c04c84fd1212363a02ec057000e01742ec80990a3d01760028057001a242402e8c3d1b6e306a02ec005231e13c402e80a700be12dc2de85c30112363c61b8b6d082a30e2044cbff182a0fbc60b405f987630646378b7f18e634b4248856f012101765188db7144d015e0038005005a314a013c05f137d001e003805d000e015c8d08007004e00140d140778c7a370c033d1bd1b75001e002800700be001c00289bf00ce001c038c0051795019e0038027000a468463b406586a22a6a02fc351159d009e013805f000a26a202fc027000e0014632405d800a030202bc0051bf501262398168804f11cc0038005004e2b3c28687a51595009e0038437000a143c239802706da069c0b48c70804f28fc3d28a44803715543ac8d58802f00144c04007800a001c00d8bc917762804013800d002e2a24024855102d22f1200bc0171775009e0ec8026809318a4341879504e9009e002800700362f245dd8a01151218a45e2877f1749006e0028db11301005e00680170a0a2e6200bcd5f1791001e00381f71936473c003c05d00be36c48c78c9b000a015c4ec838f07260dcc17585e90bda323c003851700e20f1402480172206019c00d855100ca04d426d81c6802f005c01380a3025630ba038c38f06e63e8c297820b0092087c11c9103004e44947a2405d80be001402e800d025236c41c7837300ae22a464d8393191e01240388067037e2484343892280e3326c64783351949017602f8db1071e0dcc00280571152463c278851700920d4445e81bf00b9019e046821f045a38ba02fc0a5231e00144ec805f0a2e0e4c15e838f06e600348cb912700ce33a4628406798c634fc62f405f99360e4c122838f06fe00142a08a790376017c038406580ee3ac407a405795860d444d9404992a626f485f89ba801b189c3148aa2800b00340cc8001000900462c8905a800b0014006898900221acc0248065001a00144ac89df03c6262453e8abd02060e4a024c005001a262400880650d660d444a08977138a095417c836d0c4a07746988108807b0db40a0403b892218f429a80a080470dbc7414011801a01940088023001a01941a8809515a9008e1a88ad880230034002806513610036006800500220124010801300461c240fc9191024e0c0405d8081010a192431591670cc203948c1803d10ba) (ReplayFast.packedGroup 6 0x5415b83630c8e2ab40988ac50d9600947fe4015801600440078a87158a2b1c2da83630c8e2ab4098800507aa22c47ea88251fbd0046001800f00160d2c000897e801f002c0028b23000a005400786250046004427d863d0a6a00ec5758035003223245048e82806b00144f184fb0c4a295451b81e72326463425d87290296055c33b86050995008e0118010806725ac0018a668023005400880348047005401a800509f6008c2d283631b56183c8c9803b1bfa2bac2968d04804709a400a8625000a00cc01187f70ff22be457a804d0efd008e01980230006001452a4033800a2be404a8af4804700144ae4015800200d401c862506c6191c002802314c62c6c1a880150a6a25a4588803313da0db402a4023806a00e41b18647000a008c52d8351008615ac31280050092084c58f81e70d66279a021c005100220141b6804d13ce1acc58f40238a6a00d401c86250cb613c41b1860f000a010c1ea818f00ee05bc5a180511286257c0118fa3110901461a88abc808714d4005803500720d8c323800507aa063c03b816f16860adc01291131b7a023458240338cb613c41b186310c1e001435980ab04fe0dcc01984c4807300145924035805e00e402180130436001453480790c762cec312881d103200bc01a89f30d660b645a285b5009a035a01ac005008629a459d80790ad600d41b682128087001459d80790ad600bc001896d012a2d1435989f3006a084c1b48ae680730014091403388da014200ac5050a6a18f469680150afe052c41f40159e7e34b2008c00b000a2bb43fa8d50801f0014579400b8022003c0058519000a2cb428c8ac08017003c0054013800a03dc89c800501ee0172007c0110a320004017400b869e0d4c0058005001e2982008c00b000a00e402980030022003c6bf401180a6000c01c800b002200cc0028a69021e004c0948005162a2c8403c851f07aa010c7b640138016004401980530006001401c8a69021e2c8403c852500260f547b78005236e018402980150f961a92029c0390022001402980f7226e25b2029c001002900e60088015068e0d3c1a580390002256201cc347069e00440018ab5026201e4005800509fa0f5401c85250026015c02981591faa1b2c7514057801600140018079156a0f5401c8525002646dc7ea405380f2000c55a83d51edd00e628f80d3025200a47b6403380660d1c1a7834b118a000c44c4033800a236c1a98355115e000c4424011802a002c00285bf000204a4008803311ae233c46688af07aa044c02940338022002c2df8015000204a432d84f1000a007401991a100720dbc02b8b091ab62c6202bc005002a000400585bf0252004400e865b0066468401c836f09e2015c5888d5b1669015e00280150002002c2df8129002200741ea80539ede010e002902b004a070c19780c9027e05c201cca6314b6299c1ea85b51ede20947bb4033800a16fc00a80010022007400581290066298c52d894307aa01a47b780251c0d00ce002835112c900b6002892d06a2272200ec111021e2962008c347001616fc00a800102520d8c318865b09e2004400e8ab111722a740888627005a2acc2da8f77006620946ab84a71ede03e41f289c080671c7439091270cde1b741b980ab13a500b6000800b117216fc094800505ce1acc15b85f713a64ae40458a94803b16fc00a8001068e2a7c1a38015000200741ea8aba803b1244098800b002a000432d84f106c618c41a384cd0e5215fc62388ba80230d2c1a3888312aa01cc008894a802b002c002802f0cb616fc1b184f10c620054001801d069622244bd898312f200b462383d509221b9a00ac015003b00145774015868e22cc5408a83151600462488c4702620f54373400b802200bc00a80b70016010c28c8005018e04fc030401b950a00141a38aee801700440178519000a0054063813f016e002c03a80608017004401783630c2a45b42df85290016015c127400b802200bc28c8005002a031c09f800b065e196c019855d055a0b548a082ab00ce00740aa8c7d0cd6042a00ac00b002200bc32d803306c61574294811f002a020c00d80b518aa21d200dc0050a52002c008802f00660d8c08f80152266185400d819719be018200dd2b9031610bc18d848b0bd6026200ac193088203a40424011801614a41c783930bb21e8c1568011103e06e4066867901ce065c53d86cd0002135c038899c802300441c78393055a1e8c005800501de03346608ca7036232dc2454011871e0e4c15687a3001614a43e58d570e5e1bfc43681b90362207c0c980c319be10bc3d08c970cc9002e05f80cb0172032401c881b001600446ab80588023002c00280c900720e4c06580bf000203dc2ec84f1057a11f440d846b002a0044043801b0772176c3b0869507fe01a44d84015801600141c780530a32369c030400b80a600e423e80cb019202e4002802f0a32005409f800b05e6085c411800521360932005c0390a5211540178005002a002c029847d019202e40658eeb05e21b3c1438c5680a702e4049403980a6023c1c780050a3202e4065807d012638ec77588232136054481580388133001471d8eeb20f101f6294856500a6023c1c7865b09e203240028519027e16fc29484630132000c02b807c8133032405c80cb017e0bb43f882f280a70014017838f0726)))) (q (q (ReplayFast.packedGroup 6 0x53402f4017800200248c7802514c20084004918f004a00742da873914b615ac00b8ab707aa00e445386a308d6295c2998034802f00248c7801d0e72005c52d4025a31e1ce4003801d00420094011801d00121ce402c837514dd0096004801d000e1ce48c78023155d00860008021001200740038739231e299c011c13107aa13f40148fd3236e3db2010c0090e720004559400980460084004830b2306184c32d8739004a1d541cf867f19161c1424381bd0a8208941a18026804b00240118739231e00c41a380248063002401180210616001c8c780310bb204a401b8f728063002401180070e72463c01840379ed20eec7d74031861606f42a08f751a760d1c1a18067221d009658f84f71625008e1a880250cb6001c8c783470045009632d858d231e0d441a3896680471634359803d1259008632d802300421ce4815918f0b1a0074359830b004a01cc58c402586160f541a381f7004a13f48314023804200248c78f7280430ed4004801d000e460c3188739231e15ac1a38021006227c41b6854703ce205435587490e8a19dc18a82fb004620543a2866903ce0db458f856b0436019c0b38f390b16170410286bf24e231e436d825f04f609e406a82ca8063355c004802100470d4402840218d660e4c8c787390cb60d1c2c6803720560c2c0fb80250bda0192004c34700120ed400e80210046011c0c2853308d615846eb85270789008e8c78b24804300241da801d0e72463c2da802119921cec39e91270ebe0242010cb19002e2cba004c021231e460c0038347003a005c0118008805f245434188168013184c59785d90eaa2354587836f0011008e00e85b5068e17448c186310cb6463c02c81670b260dcc05589e880430d1c2e8801d0cb61ce48c78593163201641b980ab02f2279a00ec739000e007401080450366012c622802f004628fc61b80ab06e6013a017cd571491008e39c801d004201148c78c450c52008c2398061005d008e10d9183003a18c439c8367006202ac1b98023187e013e27c806a809700f46264045803a001c8c78045007a2cd41a289ba808b008400e86290e72463c02289b5134a25a4025836701d9012e4b98045804200748c186310e72463c0228b1b166a2cc44f6853503ca2cf44fb8fad0e762cfc893874d0d1501161a2801c806327f400e4021a306184c01886f9003a0c2c2ec8755009e0494010852500a5010632d858d008a0e4a018c01d231e00c41a38b108063007439c918f0bb200c41a388d6806318a41b784b90cae34b4017c347163500760008aba800f460c30a810d0636001c0188aba800f196c003858d005d001e39c8041003a001c8c18615021a0c6c32d861300d21be41cf83b5068e012a01bc037072501a654e8c030b262ffc02c8373015605e4511404b95662abc69a804680830074086802f036600c48c186150636184c39c83d500821be41cf8ab70a8234d481584f9221d01061ea8aa7154616d400b856b0d4600e44538ab70a6611ac54980358a4e1582018c347000d00be00e91830c2a043418d802f02fe00c401a808080630434018402f805e001c8c18615021a0c6c01a8347110500d61a58006805f007400391830c2a043418d86131fea0d1c1a5894a803b044c017801d0bb2460c30a810d0636044437988bc805f044c00e85d923061854086831b0e72044445c401d800e460c30a810d06361ce400e8113156e00d44a682030a9e00bc55e40358e7206cc5598aaf0776052200ec1130922001c8c18615021a0c6c55b84f30a6a45e434b87351b81001e39c918f003a012c036806f000e045446788d9006a01044694035803a463c037804b000e045446c8739119e022403691830c2a043418d80690c6200d4465838b02ce2272003c06f000e012c8c7810f119901be0368007003a1ce48c785d900de2c245898017005501be089804a80db001c025918f02262c42003d18f164e460c309810d231e1bb437c8ff500960074318873916462cac003801715fd001e2da862908e205a40039176809700748c18615021a0c6c31886130e72463c5318a670b6a012c37c86ed156e295c69a87788097463c8c18615021a0c6c52c918f2306185418d8a630e72296c3798a60803b460c30a810d063618c432d8739231e163400e8a5b14c6250c53083d500da012c52c406d8cb61634018d1830c261ce48c78030803b196c2c6810d2306184c39c918f003a00c6376839f1e823224018401da306183c8c7811300da3e8c00e406da31e044c5878b110e722c2457e818f0056176400ec01d1199012e27a83bb009501062da8040803b460c30a810d0636463c00e406994c2045446a4067967e0f5458f406189f244c200bc4f9002d01762b5806c80b3013469f40578a1e14240154055800a3bda029c06f072501464c38051000a25aa028c3470002255a026c56b0b6a1e543cb87990e7a1a648d7404380560eec0ce403f9a9e175a01dc3b51c8900e62da8ea71e0e175201ac3bd0ad63324273873d00fd00be6e191bd0d4d00960a68943125a079c4b340138c7a12442524011805e00440008012802300942c78010804b468401740238b5e00fa00cd1b702e90046001800f068e0d3c560400b801e002c0088347069e0d2c56480031371004600783470021005669f91bd07dd0046008800b001e2a1c002834b12a2) (q (ReplayFast.packedGroup 4 0xb400484f1021e00142b5802b15ba1aac0f38d5713c900ae1dd86e31b5d006600880130066003c00280190b1a00bc0158b2f0ad60eec3718042805f015c1b78629037e357c595402d80422ca40028aed15d61bcc57940219652003c002851b0a4a001c8c1805515da184c2c6838315f200ec5794019806200144b24013802218ac019800f006200140128b29002601ec44283930a52006464787a10cca17a42c94013801e1634594862b0c520014017856b005a2be40108063163e146c58981130776004a017c00f000a2bcc46a8393071e14a400c8245012e1e841e98664805b16d431d8b29000a016402683730cda06b41c78adb0fee1fe457683771d4e059c01c91a5143500960028b23001e0044016858d006600140128adb15f22bcc1b3816c804b003c2c680051aae27843148005009227c40128b38805b00cc018800500f600bc4b380250d6600b2017c03300f600c431d800512b60d9c31480510b6a00ba019c00514aa00c40028943001e00442c6803314c62984568805880630d2c002835114b9009e1a3894e804b0db402e40238c8219144b440178b5a2b4a003d18f0e72196c00480170b1a00040038a5b06962532003c65b002e00042c68009003a001c39c918f004a008c4a140258cb6005c000858d231e1acc02081f70696) (ReplayFast.packedGroup 3 0x4c553819b1565004e02c805b06e61d741c682bd007d003e0048347002229dc545801d156e2ca45588acb0a362a941dd8d5713b60da427e801e80130024018800512d2004c01980090032003c31480050b1a2cfc59a8b3108e6033c58881d916362b841b38060803300240098033003200740028b290a362c440108b1b166a3b3c0f38d5713d900860188009002600cc00c8005003a146c5888113165218a44b184a112ce1c84767830f0f1100660028af480270024019835300f100260198011001200840124009802600440198031000a0064594800912b625844b18023188e124438e84230ad6259a004c005164a))) (q (ReplayFast.packedGroup 2 0x4c552400d8c7e004c7f785351561002e01880270011001e00483470062253c004834700222adc5948005001e001c5448a8309fa0f54098800b0de62a02005c51b139600a47e9400780120d1c0088ab7000e146c005800f0b1a2ca455e856f001a190c00b8019159a2abc551801507aa1244191837a8033) (q (ReplayFast.packedGroup 1 0x6a003c00700120d1c0068a8f151211cc0078a8a801b00241a38abf00120d1c0068ab8801f16d402d8f1c801b00241a38011000e2af4067800d03b2) (ReplayFast.packedGroup 0 0x70002000c4be8009000a0d2c57740098002001e003800b2342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34855 : (runProg 6 (evenMask 217) (s34855,get4 s34855 0) p34855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34855 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4333,(R Z7397 u52 52),(R u1 Z5 1)⟩,⟨Z917,(R Z5232 u93 93),Z917,Z917⟩,⟨Z1871,(R Z5757 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6743,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4904,(R Z7603 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5342 u32 32),Z1108,Z1108⟩,⟨Z2071,Z5886,Z2071,Z2071⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),(R Z4989 u32 32),(R Z7817 u52 52),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R (R Z5456 u45 45) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),Z6200,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3644,(R Z6939 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z653,(R (R Z5121 u32 32) u114 114),Z653,Z653⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5575 u93 93) u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2626,Z6484,Z2626,Z2626⟩,⟨Z3868,(R Z7190 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4371 u32 32) u93 93),(R Z7456 u80 80),(R u65 Z28 65)⟩,⟨Z973,Z5266,Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5781 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6761,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R Z4924 u32 32),Z7654,Z295⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),Z5976,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3427,Z6866,Z3427,Z3427⟩⟩,⟨⟨Z485,(R (R Z5042 u114 114) u115 115),Z485,Z485⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u100 100),Z6268,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3710,Z7023,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5157 u45 45) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5615 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6592,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4062,Z7221,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4532 u114 114),(R Z7483 u80 80),(R u65 Z63 65)⟩,⟨Z1009,(R (R Z5299 u114 114) u117 117),Z1009,Z1009⟩,⟨(R u7 Z1981 7),(R Z5809 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6793,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4948 u117 117),Z7713,(R u71 Z327 71)⟩,⟨Z1198,(R (R Z5395 u45 45) u109 109),Z1198,Z1198⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,⟨Z3501,(R Z6886 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z545,Z5071,Z545,Z545⟩,⟨(R Z1392 u92 92),(R Z5501 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6336 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3780,Z7063,Z3780,Z3780⟩⟩,⟨⟨(R u12 Z776 12),(R Z5184 u115 115),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1743,(R Z5635 u32 32),Z1743,Z1743⟩,⟨(R u63 Z2843 63),Z6660,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z4172 u115 115),Z7262,(R Z4172 u115 115),(R Z4172 u115 115)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4636 u45 45) u109 109) u117 117),Z7547,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5321 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5839 u114 114) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6815,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4969 u93 93),(R Z7789 u52 52),(R u7 Z343 7)⟩,⟨Z1223,(R (R Z5426 u93 93) u115 115),Z1223,Z1223⟩,⟨Z2225,(R Z6112 u80 80),Z2225,Z2225⟩,⟨Z3563,Z6906,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z564 12),Z5092,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1470 u61 61),(R (R Z5536 u93 93) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2501 u128 128),Z6420,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3828,(R Z7143 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z875,(R Z5208 u93 93),Z875,Z875⟩,⟨(R (R Z1816 u100 100) u115 115),Z5715,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2910,Z6719,Z2910,Z2910⟩,⟨(R Z4260 u93 93),(R Z7293 u80 80),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4342,(R Z7408 u80 80),(R u1 Z15 1)⟩,⟨Z942,(R Z5238 u32 32),Z942,Z942⟩,⟨(R Z1897 u45 45),(R (R Z5765 u45 45) u109 109),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2949 121),Z6747,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R Z4908 u32 32),Z7612,Z247⟩,⟨(R Z1123 u94 94),(R (R Z5346 u32 32) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2078 u100 100),Z5926,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3372,(R Z6854 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z5015 u114 114),Z7823,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5464,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6216,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3654,Z6974,Z3654,Z3654⟩⟩,⟨⟨(R Z678 u46 46),(R Z5125 u32 32),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5581 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),Z6504,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3876,(R Z7196 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4393 u93 93),(R Z7460 u80 80),(R u65 Z32 65)⟩,⟨(R u28 Z981 28),(R Z5272 u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,(R (R (R Z5790 u45 45) u109 109) u114 114),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6765,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4931 u114 114),(R Z7665 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5380,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨Z3447,Z6870,Z3447,Z3447⟩⟩,⟨⟨(R Z489 u76 76),(R Z5052 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1347 28),(R (R (R Z5484 u45 45) u109 109) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2390 126),Z6284,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3718,(R Z7038 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5165 u45 45) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5621 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6608,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4102 u115 115),Z7226,(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,Z7493,(R u65 Z67 65)⟩,⟨(R Z1018 u92 92),(R Z5304 u115 115),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1990 7),(R (R Z5820 u45 45) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4953 u32 32),Z7770,(R u71 Z331 71)⟩,⟨(R Z1206 u32 32),Z5401,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨Z3517,Z6890,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z551 12),Z5077,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1398 28),(R (R Z5511 u32 32) u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6352,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3786,(R Z7074 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z817 1),Z5193,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5640 u32 32) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2874 u115 115) u117 117),Z6680,(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩,⟨Z4182,Z7266,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4680 u114 114) u117 117),(R Z7562 u52 52),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨Z2024,(R Z5844 u115 115),Z2024,Z2024⟩,⟨(R u63 Z3230 63),Z6821,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4975 u93 93) u117 117),(R Z7796 u52 52),(R u71 Z364 71)⟩,⟨Z1227,(R Z5432 u32 32),Z1227,Z1227⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3570,Z6913,Z3570,Z3570⟩⟩,⟨⟨Z602,(R Z5097 u115 115),Z602,Z602⟩,⟨(R u62 Z1509 62),(R Z5549 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6436,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3833,Z7148,Z3833,Z3833⟩⟩,⟨⟨Z885,(R (R Z5214 u45 45) u109 109),Z885,Z885⟩,⟨(R u36 Z1822 36),(R (R Z5730 u45 45) u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2917,Z6725,Z2917,Z2917⟩,⟨Z4276,(R Z7300 u80 80),Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4354 u117 117),(R Z7428 u80 80),(R u65 Z19 65)⟩,⟨Z964,(R (R Z5242 u32 32) u115 115),Z964,Z964⟩,⟨(R (R Z1921 u109 109) u117 117),Z5771,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6751,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4914,(R Z7621 u52 52),Z270⟩,⟨(R Z1128 u94 94),(R Z5350 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z5957,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5021 u45 45) u109 109),(R Z7828 u52 52),(R u12 Z453 12)⟩,⟨(R u28 Z1300 28),(R Z5468 u115 115),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u12 Z2261 12),Z6232,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3665,Z6988,Z3665,Z3665⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5142 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5599 u32 32),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6520,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3880,(R (R Z7200 u52 52) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4408 u93 93) u117 117),(R Z7467 u80 80),(R u1 Z36 1)⟩,⟨(R Z993 u52 52),(R Z5279 u114 114),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1969,(R (R Z5794 u45 45) u109 109),Z1969,Z1969⟩,⟨Z3018,(R Z6784 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4938 u93 93),Z7675,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5385 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z3470,Z6874,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z503 12),(R Z5060 u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1378,(R Z5489 u115 115),Z1378,Z1378⟩,⟨(R Z2396 u109 109),(R Z6300 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3756,(R Z7051 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5170 u45 45) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5626 u32 32) u45 45) u109 109) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,Z6628,Z2828,Z2828⟩,⟨Z4116,Z7234,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4608 u117 117),(R Z7499 u52 52),(R u65 Z71 65)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R (R Z5825 u45 45) u109 109) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6803,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4958 u45 45) u109 109),(R Z7774 u52 52),(R u7 Z335 7)⟩,⟨Z1212,(R (R Z5408 u115 115) u117 117),Z1212,Z1212⟩,⟨Z2216,Z6072,Z2216,Z2216⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z555 12),Z5081,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R (R Z5515 u32 32) u93 93) u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2463,Z6376,Z2463,Z2463⟩,⟨Z3803,Z7089,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1768 36),(R (R Z5645 u32 32) u115 115),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2878,Z6700,Z2878,Z2878⟩,⟨(R Z4200 u93 93),Z7273,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4696 u115 115) u117 117),(R Z7576 u52 52),(R Z190 u100 100)⟩,⟨Z1081,(R (R (R Z5332 u45 45) u93 93) u109 109),Z1081,Z1081⟩,⟨Z2044,(R (R Z5855 u114 114) u115 115),Z2044,Z2044⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6827 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R Z4981 u32 32),(R Z7801 u52 52),Z387⟩,⟨Z1232,(R Z5436 u32 32),Z1232,Z1232⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3589,Z6923,Z3589,Z3589⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z5109 u93 93) u114 114),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5560 u45 45) u93 93) u109 109) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6452,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3854,Z7158,Z3854,Z3854⟩⟩,⟨⟨Z901,Z5219,Z901,Z901⟩,⟨(R u36 Z1829 36),(R (R Z5738 u114 114) u115 115),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2926 u128 128),(R Z6733 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨Z4306,(R Z7330 u52 52),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4361,(R Z7443 u80 80),(R u65 Z23 65)⟩,⟨(R Z969 u115 115),Z5258,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1925,(R Z5776 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2960 121),Z6757,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,Z4919,(R Z7632 u52 52),Z291⟩,⟨(R u7 Z1137 7),Z5370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z6862,Z3386,Z3386⟩⟩,⟨⟨Z473,(R Z5036 u114 114),(R Z7844 u52 52),Z473⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5475 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2274,Z6248,Z2274,Z2274⟩,⟨Z3677,Z7010,Z3677,Z3677⟩⟩,⟨⟨Z705,(R (R Z5149 u45 45) u109 109),Z705,Z705⟩,⟨(R u1 Z1666 1),(R (R Z5611 u32 32) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6576,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3884,Z7204,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4440 u32 32) u45 45) u109 109),(R Z7474 u80 80),(R u1 Z40 1)⟩,⟨Z1002,(R (R Z5290 u45 45) u109 109),Z1002,Z1002⟩,⟨Z1974,(R (R Z5803 u114 114) u117 117),Z1974,Z1974⟩,⟨(R u57 Z3022 57),(R Z6788 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4943,Z7697,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5391 u45 45) u109 109) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,(R Z6024 u52 52),Z2186,Z2186⟩,⟨Z3493,(R Z6879 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R Z540 u76 76),Z5066,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1388 u92 92),(R Z5496 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2411 63),(R Z6320 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3763,Z7059,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),Z5176,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1724 36),(R (R (R Z5630 u32 32) u45 45) u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 Z2836 63),Z6644,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4136 u93 93),Z7258,(R Z4136 u93 93),(R Z4136 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4624 u45 45) u109 109),Z7518,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5317,Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R (R Z5830 u45 45) u109 109) u115 115),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3121 u92 92),Z6810,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),Z4963,Z7781,(R u7 Z339 7)⟩,⟨Z1219,Z5415,Z1219,Z1219⟩,⟨Z2221,Z6092,Z2221,Z2221⟩,⟨Z3546,(R Z6899 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5086,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1455,(R (R Z5519 u32 32) u93 93),Z1455,Z1455⟩,⟨(R (R Z2480 u46 46) u64 64),Z6400,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3821,Z7122,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z853 65),(R Z5202 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,Z5710,Z1802,Z1802⟩,⟨(R (R Z2902 u54 54) u64 64),Z6714,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4240 u117 117),Z7283,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4714 u117 117),Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u54 54),(R (R Z5336 u93 93) u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2058,(R (R Z5863 u115 115) u117 117),Z2058,Z2058⟩,⟨Z3320,Z6833,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4985 u32 32) u114 114),(R Z7810 u52 52),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z5440 u32 32),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),Z6180,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3611,(R Z6932 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5117 u32 32),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u63 Z1569 63),(R (R Z5566 u93 93) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6468,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3861,(R Z7173 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R Z913 u114 114),(R Z5228 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5748 u117 117),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u57 Z2933 57),Z6739,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4319 u32 32),Z7364,(R Z4319 u32 32),(R Z4319 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R Z7398 u80 80),(R u1 Z6 1)⟩,⟨Z926,(R Z5233 u93 93),Z926,Z926⟩,⟨(R Z1893 u45 45),Z5758,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2946 57),Z6744,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4905,Z7604,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5343 u32 32),Z1114,Z1114⟩,⟨Z2072,Z5890,Z2072,Z2072⟩,⟨Z3331,Z6850,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),Z5005,Z7818,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5458 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6204,Z2254,Z2254⟩,⟨Z3645,(R Z6940 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z654,(R (R Z5122 u32 32) u115 115),Z654,Z654⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5577 u93 93) u115 115) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2629,(R Z6488 u52 52),Z2629,Z2629⟩,⟨Z3873,(R Z7193 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4389 u45 45) u93 93) u109 109),(R Z7457 u80 80),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),Z5268,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,(R Z5783 u117 117),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6762 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,Z4927,Z7656,Z296⟩,⟨(R u7 Z1146 7),(R Z5376 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,Z5980,Z2160,Z2160⟩,⟨Z3441,(R Z6867 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z486,(R (R Z5043 u114 114) u117 117),Z486,Z486⟩,⟨(R u28 Z1342 28),(R (R Z5481 u45 45) u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6272,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3712,Z7024,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z716 7),Z5158,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5617 u32 32) u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),(R Z6596 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4084,Z7223,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R (R Z7484 u52 52) u80 80),(R u65 Z64 65)⟩,⟨Z1012,(R Z5300 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1984 7),(R (R (R Z5817 u45 45) u109 109) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6794,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4949,(R Z7721 u52 52),(R u71 Z328 71)⟩,⟨(R Z1203 u32 32),(R Z5397 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2200,Z6040,Z2200,Z2200⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z547 12),Z5073,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1393,(R Z5503 u117 117),Z1393,Z1393⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6340 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3782,(R Z7068 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R Z782 u32 32),(R Z5187 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1756,(R Z5636 u32 32),Z1756,Z1756⟩,⟨Z2848,Z6664,Z2848,Z2848⟩,⟨(R Z4174 u117 117),(R Z7263 u52 52),(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4642 u45 45) u109 109),Z7548,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5322 u115 115),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5840 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R Z6816 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4971 u45 45) u93 93) u109 109),Z7790,(R u7 Z344 7)⟩,⟨Z1224,(R (R Z5427 u93 93) u117 117),Z1224,Z1224⟩,⟨Z2226,Z6120,Z2226,Z2226⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5093,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R Z1471 u61 61),(R Z5544 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6424,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3829,Z7145,Z3829,Z3829⟩⟩,⟨⟨Z877,(R Z5209 u32 32),Z877,Z877⟩,⟨(R Z1817 u115 115),(R (R Z5717 u45 45) u109 109),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2911,Z6720,Z2911,Z2911⟩,⟨(R Z4264 u32 32),(R Z7295 u80 80),(R Z4264 u32 32),(R Z4264 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4346 u114 114),(R Z7410 u80 80),(R u1 Z16 1)⟩,⟨Z943,(R (R (R Z5239 u32 32) u45 45) u109 109),Z943,Z943⟩,⟨Z1898,(R Z5768 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2950 121),Z6748,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,Z4910,Z7613,Z267⟩,⟨(R Z1124 u94 94),(R (R Z5347 u32 32) u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2079 u100 100),Z5934,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3373,Z6855,Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z5016 u115 115),Z7824,Z436⟩,⟨Z1288,(R (R Z5465 u45 45) u109 109),Z1288,Z1288⟩,⟨(R u12 Z2258 12),Z6220,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3656,Z6976,Z3656,Z3656⟩⟩,⟨⟨Z683,Z5138,Z683,Z683⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5582 u93 93) u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2637 u52 52),Z6508,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3877,(R Z7197 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4404 u93 93) u115 115),(R Z7461 u80 80),(R u65 Z33 65)⟩,⟨Z982,(R Z5273 u117 117),Z982,Z982⟩,⟨Z1962,(R (R (R Z5791 u45 45) u109 109) u115 115),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4933 u117 117),Z7667,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5382 u45 45) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z6000,Z2166,Z2166⟩,⟨Z3449,Z6871,Z3449,Z3449⟩⟩,⟨⟨(R Z490 u76 76),Z5054,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1349 28),(R (R Z5485 u45 45) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2391 126),(R Z6288 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,Z7044,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5167 u45 45) u109 109) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5622 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6612,Z2825,Z2825⟩,⟨(R Z4108 u117 117),Z7227,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,Z7495,(R u65 Z68 65)⟩,⟨(R Z1020 u92 92),(R Z5305 u115 115),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z5821 u45 45) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6800,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4955,Z7771,(R u71 Z332 71)⟩,⟨(R Z1207 u32 32),(R (R Z5403 u114 114) u115 115),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5078,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R Z5512 u32 32) u93 93),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2454,Z6356,Z2454,Z2454⟩,⟨Z3787,(R Z7075 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),(R Z5194 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5641 u32 32) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6684 u52 52),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4184,Z7267,Z4184,Z4184⟩⟩⟩,⟨⟨⟨Z179,(R Z4684 u114 114),(R Z7566 u52 52),Z179⟩,⟨Z1077,(R (R Z5327 u32 32) u93 93),Z1077,Z1077⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨(R u63 Z3231 63),Z6822,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4976 u93 93),Z7798,(R u71 Z366 71)⟩,⟨Z1228,(R Z5433 u32 32),Z1228,Z1228⟩,⟨Z2238,Z6144,Z2238,Z2238⟩,⟨Z3581,(R Z6915 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z605,Z5099,Z605,Z605⟩,⟨(R u62 Z1510 62),(R (R (R Z5551 u45 45) u93 93) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),Z6440,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3835,Z7153,Z3835,Z3835⟩⟩,⟨⟨Z888,(R Z5216 u114 114),Z888,Z888⟩,⟨(R u36 Z1823 36),(R Z5732 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2920,Z6726,Z2920,Z2920⟩,⟨(R Z4289 u114 114),(R Z7301 u80 80),(R Z4289 u114 114),(R Z4289 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R Z7433 u80 80),(R u65 Z20 65)⟩,⟨(R Z966 u115 115),(R (R Z5243 u32 32) u117 117),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5772,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6752,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4915 u114 114),(R Z7625 u52 52),Z271⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5960,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5031 u45 45) u109 109) u115 115),(R Z7830 u52 52),(R u12 Z456 12)⟩,⟨(R u28 Z1302 28),Z5470,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z6236 u80 80),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3668,Z7001,Z3668,Z3668⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5144 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5606 u32 32),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6524,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3881,(R Z7201 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4412 u93 93),(R Z7468 u80 80),(R u1 Z37 1)⟩,⟨Z997,(R (R Z5285 u45 45) u109 109),Z997,Z997⟩,⟨Z1971,(R Z5798 u117 117),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6785 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4939 u32 32),(R Z7676 u52 52),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5387,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨Z3472,Z6875,Z3472,Z3472⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨Z1379,(R Z5490 u117 117),Z1379,Z1379⟩,⟨Z2401,(R Z6304 u80 80),Z2401,Z2401⟩,⟨Z3759,Z7052,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R Z5172 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R (R (R (R Z5627 u32 32) u45 45) u109 109) u115 115),Z1706,Z1706⟩,⟨Z2829,Z6632,Z2829,Z2829⟩,⟨Z4126,Z7239,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4614,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z5313 u93 93),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R (R (R Z5826 u45 45) u109 109) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,(R Z6804 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z336 7),Z4959,Z7775,(R u7 Z336 7)⟩,⟨Z1213,(R Z5409 u115 115),Z1213,Z1213⟩,⟨Z2217,Z6076,Z2217,Z2217⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5082 u114 114),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R (R Z5516 u32 32) u93 93) u115 115),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2472,Z6380,Z2472,Z2472⟩,⟨Z3805,Z7101,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),Z5199,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1770 36),(R (R Z5647 u32 32) u117 117),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2888,Z6708,Z2888,Z2888⟩,⟨(R Z4201 u32 32),Z7274,(R Z4201 u32 32),(R Z4201 u32 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4700 u115 115),Z7582,(R (R Z191 u76 76) u100 100)⟩,⟨Z1082,(R Z5333 u93 93),Z1082,Z1082⟩,⟨(R u36 Z2047 36),(R (R Z5857 u114 114) u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6828,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4982 u32 32),(R Z7806 u52 52),(R u1 Z392 1)⟩,⟨Z1233,(R (R Z5437 u32 32) u114 114),Z1233,Z1233⟩,⟨Z2243,Z6172,Z2243,Z2243⟩,⟨Z3608,Z6924,Z3608,Z3608⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5110 u93 93) u115 115),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,(R (R (R (R Z5561 u45 45) u93 93) u109 109) u115 115),Z1553,Z1553⟩,⟨Z2570,Z6457,Z2570,Z2570⟩,⟨Z3858,Z7162,Z3858,Z3858⟩⟩,⟨⟨Z904,Z5220,Z904,Z904⟩,⟨(R u36 Z1831 36),(R (R Z5739 u114 114) u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2928 u128 128),Z6735,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4308,Z7337,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R Z7453 u80 80),(R u65 Z25 65)⟩,⟨Z970,Z5261,Z970,Z970⟩,⟨Z1928,(R Z5777 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6758,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4921,Z7637,Z292⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5968,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨Z476,(R Z5037 u115 115),(R Z7848 u52 52),Z476⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5476 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2280,Z6252,Z2280,Z2280⟩,⟨Z3696,Z7015,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z707 7),Z5150,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5612 u32 32) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,⟨Z3885,Z7207,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4448 u32 32) u114 114),(R Z7475 u80 80),(R u1 Z41 1)⟩,⟨Z1003,(R Z5292 u114 114),Z1003,Z1003⟩,⟨Z1975,(R Z5804 u114 114),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6789 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4944 u45 45) u109 109),Z7699,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5392 u45 45) u109 109) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨Z3496,(R Z6883 u52 52),Z3496,Z3496⟩⟩,⟨⟨(R Z541 u76 76),(R Z5067 u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1389 u92 92),(R Z5497 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2423 u45 45),(R Z6324 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3775,Z7060,Z3775,Z3775⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5178 u114 114) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1726 36),(R (R Z5632 u32 32) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2837,(R Z6648 u52 52),Z2837,Z2837⟩,⟨(R (R Z4160 u45 45) u109 109),Z7259,(R (R Z4160 u45 45) u109 109),(R (R Z4160 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4630 u45 45) u109 109) u115 115),(R Z7520 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5318,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R (R (R Z5832 u45 45) u109 109) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6811,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4964,(R Z7785 u52 52),(R u7 Z340 7)⟩,⟨Z1220,(R (R Z5418 u32 32) u93 93),Z1220,Z1220⟩,⟨Z2222,Z6100,Z2222,Z2222⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z561 12),(R Z5088 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1461,(R Z5532 u93 93),Z1461,Z1461⟩,⟨Z2481,Z6404,Z2481,Z2481⟩,⟨Z3823,Z7124,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z5203 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),(R Z5711 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6715,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4244,(R Z7285 u52 52),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),Z7599,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5337 u93 93),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2059,(R (R Z5864 u115 115) u117 117),Z2059,Z2059⟩,⟨Z3321,Z6834,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4986 u32 32) u115 115),Z7811,(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5441 u32 32),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2249 12),Z6184,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3613,(R Z6934 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5118 u32 32),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1574 u32 32),(R (R Z5568 u93 93) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2585 u54 54),Z6472,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3862,Z7179,Z3862,Z3862⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5229 u93 93) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5750,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z2939 57),Z6740,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4320 u32 32),Z7384,(R Z4320 u32 32),(R Z4320 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4335,(R Z7403 u80 80),(R u1 Z7 1)⟩,⟨Z938,(R Z5236 u32 32),Z938,Z938⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4906,Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R (R Z5344 u32 32) u45 45) u109 109),Z1115,Z1115⟩,⟨Z2076,Z5910,Z2076,Z2076⟩,⟨Z3335,Z6851,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),(R Z5006 u114 114),Z7820,(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5460 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2255 12),Z6208,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3649,Z6955,Z3649,Z3649⟩⟩,⟨⟨Z657,(R (R Z5123 u32 32) u117 117),Z657,Z657⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5578 u93 93) u115 115),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,Z6492,Z2632,Z2632⟩,⟨Z3874,(R Z7194 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4390 u45 45) u93 93) u109 109),(R Z7458 u80 80),(R u65 Z30 65)⟩,⟨Z976,Z5270,Z976,Z976⟩,⟨Z1953,(R Z5784 u117 117),Z1953,Z1953⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6763,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4929 u45 45) u109 109),(R Z7658 u52 52),Z297⟩,⟨(R u7 Z1148 7),(R Z5377 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),Z5984,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,Z6868,Z3443,Z3443⟩⟩,⟨⟨(R Z487 u76 76),(R Z5044 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1343 28),(R (R (R Z5482 u45 45) u109 109) u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u126 Z2386 126),Z6276,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,(R Z7036 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z719 7),(R Z5160 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R Z5619 u32 32) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z6600,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4092 u45 45) u109 109),Z7224,(R (R Z4092 u45 45) u109 109),(R (R Z4092 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4546,(R (R Z7488 u52 52) u80 80),(R u65 Z65 65)⟩,⟨Z1015,(R Z5301 u114 114),Z1015,Z1015⟩,⟨(R u7 Z1986 7),(R (R (R Z5818 u45 45) u109 109) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4950,(R Z7728 u52 52),(R u71 Z329 71)⟩,⟨(R Z1204 u32 32),(R Z5398 u115 115),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2206,(R Z6044 u80 80),Z2206,Z2206⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z548 12),(R Z5074 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1396 28),Z5506,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6344 u52 52) u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3783,(R Z7070 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z811,(R Z5188 u117 117),Z811,Z811⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5638 u32 32) u114 114) u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z6668 u52 52),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩,⟨(R Z4176 u117 117),Z7264,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4660 u117 117),(R Z7550 u52 52),(R u36 Z157 36)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5323 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5841 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6817,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4972 u93 93),Z7791,(R u71 Z361 71)⟩,⟨Z1225,(R Z5428 u93 93),Z1225,Z1225⟩,⟨Z2230,Z6124,Z2230,Z2230⟩,⟨Z3566,Z6911,Z3566,Z3566⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5094 u45 45) u109 109),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1472 u61 61),(R (R Z5545 u93 93) u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6428,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3830,Z7146,Z3830,Z3830⟩⟩,⟨⟨Z879,Z5212,Z879,Z879⟩,⟨(R u36 Z1819 36),Z5718,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2914,Z6723,Z2914,Z2914⟩,⟨Z4269,(R Z7298 u80 80),Z4269,Z4269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4348 u114 114),(R Z7417 u80 80),(R u1 Z17 1)⟩,⟨Z945,(R Z5240 u32 32),Z945,Z945⟩,⟨(R Z1919 u109 109),(R Z5769 u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),(R Z6749 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4911,Z7619,Z268⟩,⟨(R Z1126 u94 94),(R (R Z5348 u32 32) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u100 100),Z5950,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨Z440,Z5018,(R Z7825 u52 52),Z440⟩,⟨(R u28 Z1290 28),Z5466,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2259 36),Z6224,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3658,Z6978,Z3658,Z3658⟩⟩,⟨⟨Z696,Z5139,Z696,Z696⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5584 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2710,Z6512,Z2710,Z2710⟩,⟨Z3878,(R Z7198 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4405 u93 93) u117 117),(R Z7463 u80 80),(R u65 Z34 65)⟩,⟨(R u28 Z984 28),Z5274,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,(R (R (R Z5792 u45 45) u109 109) u117 117),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6779 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4935,(R Z7671 u52 52),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z6004,Z2173,Z2173⟩,⟨Z3456,(R Z6872 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R Z492 u76 76),Z5058,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1351 28),(R (R Z5486 u45 45) u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u126 Z2393 126),Z6292,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3722,Z7048,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5168 u45 45) u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5623 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2826,Z6616,Z2826,Z2826⟩,⟨Z4112,Z7229,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4590 u45 45) u109 109),Z7496,(R u65 Z69 65)⟩,⟨(R Z1021 u92 92),(R Z5307 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5823 u45 45) u109 109) u114 114) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6801,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),Z4956,Z7772,(R u71 Z333 71)⟩,⟨Z1209,(R Z5405 u114 114),Z1209,Z1209⟩,⟨Z2213,Z6060,Z2213,Z2213⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z553 12),Z5079,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1403 28),(R (R (R (R Z5513 u32 32) u45 45) u93 93) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2459,Z6360,Z2459,Z2459⟩,⟨Z3789,(R Z7076 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R Z5195 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5643 u32 32) u115 115) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6688,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,⟨Z4192,Z7268,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4686 u114 114),Z7569,(R Z188 u76 76)⟩,⟨Z1078,(R Z5330 u93 93),Z1078,Z1078⟩,⟨(R u36 Z2041 36),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6823,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4977 u93 93),Z7799,(R u71 Z367 71)⟩,⟨Z1229,(R Z5434 u32 32),Z1229,Z1229⟩,⟨Z2239,Z6148,Z2239,Z2239⟩,⟨Z3583,Z6918,Z3583,Z3583⟩⟩,⟨⟨Z620,Z5100,Z620,Z620⟩,⟨(R u62 Z1518 62),(R (R Z5553 u93 93) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2512 57),(R Z6444 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3839,Z7154,Z3839,Z3839⟩⟩,⟨⟨Z892,(R Z5217 u115 115),Z892,Z892⟩,⟨(R u36 Z1825 36),(R Z5734 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2923,Z6731,Z2923,Z2923⟩,⟨(R Z4291 u114 114),Z7314,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4358,(R Z7435 u80 80),(R u65 Z21 65)⟩,⟨(R Z967 u115 115),(R Z5244 u32 32),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5774 u114 114) u115 115),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6755,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4917 u117 117),(R Z7628 u52 52),Z288⟩,⟨(R u7 Z1132 7),Z5364,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5961,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨Z459,(R (R (R Z5032 u45 45) u109 109) u117 117),(R Z7832 u52 52),Z459⟩,⟨Z1313,Z5471,Z1313,Z1313⟩,⟨Z2269,Z6240,Z2269,Z2269⟩,⟨Z3670,Z7003,Z3670,Z3670⟩⟩,⟨⟨(R Z703 u94 94),Z5145,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R (R (R Z5609 u32 32) u45 45) u109 109),Z1659,Z1659⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6532,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3882,Z7202,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4416 u93 93),(R Z7469 u80 80),(R u1 Z38 1)⟩,⟨Z999,(R (R (R Z5287 u45 45) u109 109) u115 115),Z999,Z999⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R u57 Z3020 57),(R Z6786 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4941,(R Z7683 u52 52),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5388,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6016,Z2183,Z2183⟩,⟨Z3488,(R Z6876 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z535,Z5063,Z535,Z535⟩,⟨Z1384,(R (R Z5494 u114 114) u115 115),Z1384,Z1384⟩,⟨(R u63 Z2407 63),(R Z6308 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3760,Z7054,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z748 71),(R Z5173 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R (R (R Z5628 u32 32) u45 45) u109 109) u117 117),Z1712,Z1712⟩,⟨(R u63 Z2830 63),Z6636,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4130,Z7242,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4616,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5314 u32 32),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5828 u45 45) u109 109) u115 115) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6806,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4960 u114 114),Z7777,(R u7 Z337 7)⟩,⟨Z1215,(R Z5410 u115 115),Z1215,Z1215⟩,⟨Z2219,Z6080,Z2219,Z2219⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z557 12),(R Z5083 u115 115),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R (R Z5517 u32 32) u93 93) u117 117),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6384,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3806,Z7112,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5200 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),(R (R Z5648 u32 32) u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6712 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4224 u45 45) u109 109),(R Z7276 u52 52),(R (R Z4224 u45 45) u109 109),(R (R Z4224 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4702 u115 115),(R Z7586 u52 52),(R (R Z192 u76 76) u100 100)⟩,⟨Z1087,(R (R Z5334 u93 93) u114 114),Z1087,Z1087⟩,⟨(R u36 Z2048 36),(R (R Z5858 u114 114) u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3318,Z6831,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4983 u32 32) u45 45) u109 109),Z7808,(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5438 u32 32) u115 115),Z1235,Z1235⟩,⟨(R u36 Z2244 36),(R Z6174 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3609,Z6925,Z3609,Z3609⟩⟩,⟨⟨Z626,(R (R Z5111 u93 93) u117 117),Z626,Z626⟩,⟨(R u63 Z1566 63),(R (R (R (R Z5562 u45 45) u93 93) u109 109) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6460,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3859,Z7167,Z3859,Z3859⟩⟩,⟨⟨Z907,(R (R Z5222 u32 32) u93 93),Z907,Z907⟩,⟨(R u36 Z1833 36),(R Z5741 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2929 u128 128),Z6736,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R Z4316 u93 93),Z7347,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4363,(R Z7454 u80 80),(R u65 Z26 65)⟩,⟨Z971,(R Z5262 u114 114),Z971,Z971⟩,⟨Z1931,(R (R Z5779 u115 115) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4922,Z7639,Z293⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5970 u80 80),Z2136,Z2136⟩,⟨Z3390,Z6864,Z3390,Z3390⟩⟩,⟨⟨Z483,(R Z5038 u117 117),(R Z7851 u52 52),Z483⟩,⟨(R Z1339 u94 94),(R Z5477 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6260,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3707,Z7016,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R Z5151 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),(R (R Z5613 u32 32) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2738,Z6584,Z2738,Z2738⟩,⟨(R Z3918 u93 93),Z7215,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4464 u32 32),(R Z7476 u80 80),(R u1 Z42 1)⟩,⟨Z1006,(R Z5294 u117 117),Z1006,Z1006⟩,⟨Z1976,(R Z5805 u114 114),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6790 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4946 u114 114),Z7705,(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z5393 u45 45) u109 109) u117 117),Z1182,Z1182⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨(R Z543 u76 76),(R Z5068 u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1390 u92 92),(R (R Z5499 u115 115) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2432,(R Z6328 u80 80),Z2432,Z2432⟩,⟨Z3776,Z7061,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z5179 u114 114) u117 117),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1729,(R (R Z5633 u32 32) u115 115),Z1729,Z1729⟩,⟨(R u63 Z2839 63),Z6652,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4168 u114 114),Z7260,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4632 u45 45) u109 109) u115 115),Z7531,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R Z5319 u45 45) u109 109),Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R (R (R Z5833 u45 45) u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6812,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4966 u32 32) u93 93),Z7787,(R u7 Z341 7)⟩,⟨Z1221,(R Z5421 u93 93),Z1221,Z1221⟩,⟨Z2223,Z6104,Z2223,Z2223⟩,⟨Z3548,Z6903,Z3548,Z3548⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5089 u32 32),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1464,(R (R (R Z5534 u45 45) u93 93) u109 109),Z1464,Z1464⟩,⟨Z2485,Z6408,Z2485,Z2485⟩,⟨Z3826,Z7137,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z856 65),Z5205,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5713 u117 117),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2905,(R Z6716 u80 80),Z2905,Z2905⟩,⟨Z4246,(R Z7288 u52 52),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4722,Z7601,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5338 u93 93),Z1103,Z1103⟩,⟨Z2064,(R Z5866 u115 115),Z2064,Z2064⟩,⟨Z3322,(R Z6837 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4987 u32 32) u117 117),(R Z7813 u52 52),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5454,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6188,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3620,(R Z6937 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5119 u32 32) u45 45) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1584,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1584,Z1584⟩,⟨(R (R Z2586 u52 52) u54 54),Z6476,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3863,Z7182,Z3863,Z3863⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5230 u93 93) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5754,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u57 Z2940 57),Z6741,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4328,Z7385,Z4328,Z4328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4340 u45 45) u109 109),(R Z7405 u80 80),(R u1 Z10 1)⟩,⟨Z940,(R Z5237 u32 32),Z940,Z940⟩,⟨(R Z1895 u45 45),(R (R (R Z5764 u45 45) u109 109) u117 117),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6746 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4907 u93 93),Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5345 u32 32),Z1118,Z1118⟩,⟨(R Z2077 u100 100),Z5918,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z5008 u117 117),(R Z7821 u52 52),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5461,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2256 36),Z6212,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3653,Z6965,Z3653,Z3653⟩⟩,⟨⟨Z663,(R Z5124 u32 32),Z663,Z663⟩,⟨(R Z1604 u127 127),(R (R Z5579 u93 93) u115 115),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),Z6500,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3875,(R Z7195 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4392 u45 45) u93 93) u109 109),(R (R Z7459 u52 52) u80 80),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R Z5271 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,Z5786,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z298,Z4930,Z7659,Z298⟩,⟨(R u7 Z1149 7),Z5379,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),Z5988,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3446,Z6869,Z3446,Z3446⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5047 u115 115) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1346 28),(R (R (R Z5483 u45 45) u109 109) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2388 126),Z6280,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3716,Z7037,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),Z5163,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5620 u32 32) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z6604,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4098 u114 114),(R Z7225 u52 52),(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4568 u114 114),Z7490,(R u65 Z66 65)⟩,⟨(R Z1017 u92 92),(R (R Z5303 u115 115) u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1987 7),(R (R (R Z5819 u45 45) u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6798,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4952 u93 93),Z7769,(R u71 Z330 71)⟩,⟨Z1205,Z5400,Z1205,Z1205⟩,⟨Z2207,Z6048,Z2207,Z2207⟩,⟨Z3515,Z6889,Z3515,Z3515⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5075 u32 32),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5510 u32 32) u93 93),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R Z2452 u127 127),(R Z6348 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3784,(R Z7073 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z814 1),Z5190,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R (R (R Z5639 u32 32) u114 114) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6672,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,⟨Z4180,Z7265,Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4676 u114 114) u115 115),Z7557,(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5324,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5843 u115 115) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3228 63),Z6818,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4974 u93 93) u115 115),(R Z7792 u52 52),(R u71 Z363 71)⟩,⟨Z1226,(R Z5429 u93 93),Z1226,Z1226⟩,⟨Z2233,Z6128,Z2233,Z2233⟩,⟨Z3568,Z6912,Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z5096 u114 114),Z599,Z599⟩,⟨(R u62 Z1507 62),(R Z5548 u93 93),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6432,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3831,Z7147,Z3831,Z3831⟩⟩,⟨⟨Z882,Z5213,Z882,Z882⟩,⟨(R u36 Z1820 36),Z5723,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2916,Z6724,Z2916,Z2916⟩,⟨Z4271,(R Z7299 u80 80),Z4271,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4352 u115 115),(R (R Z7421 u52 52) u80 80),(R u1 Z18 1)⟩,⟨Z948,(R (R Z5241 u32 32) u114 114),Z948,Z948⟩,⟨(R Z1920 u117 117),(R Z5770 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6750,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R (R Z4913 u45 45) u109 109),Z7620,Z269⟩,⟨(R Z1127 u94 94),(R Z5349 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2082 u100 100),Z5956,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z452 12),Z5019,Z7827,(R u12 Z452 12)⟩,⟨(R u28 Z1299 28),(R Z5467 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z6228 u52 52),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3663,Z6986,Z3663,Z3663⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5141,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5598 u32 32),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6516,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3879,(R Z7199 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4407 u93 93) u117 117),(R (R Z7466 u52 52) u80 80),Z35⟩,⟨(R u28 Z987 28),Z5275,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1966,(R (R Z5793 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6780 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4937,Z7674,(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5384 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z6006,Z2175,Z2175⟩,⟨Z3469,Z6873,Z3469,Z3469⟩⟩,⟨⟨Z493,(R Z5059 u93 93),Z493,Z493⟩,⟨Z1358,(R Z5488 u114 114),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R Z6296 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3754,Z7049,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5169 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5625 u32 32) u45 45) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2827 63),Z6620,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4114,Z7232,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4600 u114 114),Z7498,(R u65 Z70 65)⟩,⟨(R Z1022 u92 92),(R Z5308 u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5824 u45 45) u109 109) u114 114) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u28 Z3081 28),Z6802,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z334,Z4957,Z7773,Z334⟩,⟨Z1210,(R Z5406 u114 114),Z1210,Z1210⟩,⟨Z2214,Z6068,Z2214,Z2214⟩,⟨Z3522,Z6894,Z3522,Z3522⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5080 u45 45) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R Z5514 u32 32) u93 93),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2461,Z6368,Z2461,Z2461⟩,⟨Z3801,(R Z7079 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),Z5197,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5644 u32 32) u115 115),Z1765,Z1765⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6692,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,⟨Z4194,(R Z7270 u52 52),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4688 u114 114),Z7572,(R (R Z189 u76 76) u100 100)⟩,⟨Z1079,(R Z5331 u93 93),Z1079,Z1079⟩,⟨(R u36 Z2042 36),(R (R Z5854 u114 114) u115 115),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6824,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4980 u32 32),Z7800,(R u71 Z370 71)⟩,⟨Z1231,(R (R (R Z5435 u32 32) u45 45) u109 109),Z1231,Z1231⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨Z3585,Z6920,Z3585,Z3585⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5102 u32 32) u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1519 62),(R (R (R Z5559 u45 45) u93 93) u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3840,(R Z7156 u52 52),Z3840,Z3840⟩⟩,⟨⟨Z895,(R Z5218 u117 117),Z895,Z895⟩,⟨(R u36 Z1827 36),Z5736,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2925 u128 128),Z6732,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4292 u114 114),Z7326,(R Z4292 u114 114),(R Z4292 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4360,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨(R Z968 u115 115),(R Z5245 u32 32),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1924,(R (R Z5775 u114 114) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z6756,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,Z4918,(R Z7630 u52 52),Z289⟩,⟨(R u7 Z1135 7),(R Z5367 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z6861 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z472,(R (R Z5034 u45 45) u109 109),Z7834,Z472⟩,⟨Z1322,(R (R Z5473 u45 45) u109 109),Z1322,Z1322⟩,⟨Z2271,Z6244,Z2271,Z2271⟩,⟨Z3672,Z7008,Z3672,Z3672⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5146,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5610 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6572,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3883,Z7203,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4438 u32 32) u45 45) u109 109),(R (R Z7472 u52 52) u80 80),(R u1 Z39 1)⟩,⟨Z1000,(R (R (R Z5288 u45 45) u109 109) u117 117),Z1000,Z1000⟩,⟨Z1973,(R (R Z5802 u114 114) u115 115),Z1973,Z1973⟩,⟨(R u57 Z3021 57),(R Z6787 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4942,(R Z7687 u52 52),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5390 u45 45) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6020,Z2185,Z2185⟩,⟨Z3491,Z6878,Z3491,Z3491⟩⟩,⟨⟨Z538,(R (R Z5065 u45 45) u109 109),Z538,Z538⟩,⟨Z1386,(R (R Z5495 u114 114) u117 117),Z1386,Z1386⟩,⟨(R u63 Z2409 63),(R Z6316 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3762,Z7056,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z749 71),Z5175,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1723 36),(R (R (R Z5629 u32 32) u45 45) u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2831,Z6640,Z2831,Z2831⟩,⟨Z4132,Z7244,Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4622 u45 45) u109 109),Z7516,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5316,Z1038,Z1038⟩,⟨(R u71 Z2010 71),(R (R (R Z5829 u45 45) u109 109) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6807,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4961 u115 115),(R Z7780 u52 52),(R u7 Z338 7)⟩,⟨Z1217,(R Z5412 u117 117),Z1217,Z1217⟩,⟨Z2220,Z6084,Z2220,Z2220⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5085,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5518 u32 32) u93 93),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6392,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3820,Z7114,Z3820,Z3820⟩⟩,⟨⟨(R u65 Z851 65),Z5201,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5650 u32 32),Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6713,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4232 u114 114),Z7278,(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4712 u117 117),Z7597,(R (R Z193 u76 76) u100 100)⟩,⟨Z1088,(R (R Z5335 u93 93) u115 115),Z1088,Z1088⟩,⟨Z2054,(R Z5860 u114 114),Z2054,Z2054⟩,⟨Z3319,Z6832,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R Z4984 u32 32),Z7809,(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),(R (R Z5439 u32 32) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2246 12),(R Z6176 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3610,Z6926,Z3610,Z3610⟩⟩,⟨⟨(R Z646 u93 93),(R Z5113 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1568 63),(R (R (R Z5563 u45 45) u93 93) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6464,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3860,(R Z7172 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R Z912 u114 114),(R (R (R Z5227 u45 45) u93 93) u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1836 36),(R Z5745 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2930 u128 128),Z6737,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4317 u32 32),Z7362,(R Z4317 u32 32),(R Z4317 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,(R Z7455 u80 80),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R Z5264 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,(R Z5780 u115 115),Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4923 u93 93),Z7652,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5374 u45 45) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z5972 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3425,Z6865,Z3425,Z3425⟩⟩,⟨⟨Z484,Z5039,(R Z7852 u52 52),Z484⟩,⟨(R (R Z1340 u92 92) u94 94),Z5478,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6264,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3708,Z7022,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),Z5155,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1678 1),(R Z5614 u32 32),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6588,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4060,Z7218,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4524 u45 45) u109 109),(R (R Z7481 u52 52) u80 80),(R u65 Z62 65)⟩,⟨Z1008,(R (R Z5298 u114 114) u115 115),Z1008,Z1008⟩,⟨Z1977,(R (R Z5807 u115 115) u117 117),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6791 u52 52) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4947 u115 115),Z7707,(R u71 Z326 71)⟩,⟨Z1195,(R (R Z5394 u45 45) u109 109),Z1195,Z1195⟩,⟨Z2194,Z6032,Z2194,Z2194⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩,⟨⟨(R Z544 u76 76),(R Z5069 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1391 u92 92),(R Z5500 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2434,(R Z6332 u80 80),Z2434,Z2434⟩,⟨Z3778,Z7062,Z3778,Z3778⟩⟩,⟨⟨(R u12 Z771 12),(R Z5181 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1737,(R (R Z5634 u32 32) u117 117),Z1737,Z1737⟩,⟨(R u63 Z2840 63),Z6656,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4171 u115 115),Z7261,(R Z4171 u115 115),(R Z4171 u115 115)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4633 u45 45) u109 109) u117 117),Z7538,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5320,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z6813,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4968 u93 93),Z7788,(R u7 Z342 7)⟩,⟨Z1222,(R (R (R Z5423 u45 45) u93 93) u109 109),Z1222,Z1222⟩,⟨Z2224,Z6108,Z2224,Z2224⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5091,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R Z1469 u61 61),(R Z5535 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2491,Z6416,Z2491,Z2491⟩,⟨Z3827,Z7140,Z3827,Z3827⟩⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨(R (R Z1815 u100 100) u115 115),Z5714,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2908,Z6717,Z2908,Z2908⟩,⟨Z4248,(R Z7292 u52 52),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4724,Z7602,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5341 u32 32),Z1105,Z1105⟩,⟨Z2070,(R Z5869 u117 117),Z2070,Z2070⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R Z4988 u32 32),Z7816,(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5455,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u12 Z2252 12),Z6192,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3641,(R Z6938 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z652,(R Z5120 u32 32),Z652,Z652⟩,⟨Z1585,(R (R Z5574 u93 93) u114 114),Z1585,Z1585⟩,⟨Z2625,Z6480,Z2625,Z2625⟩,⟨Z3866,(R Z7188 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5231 u93 93) u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5755 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 Z2941 57),Z6742,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4330,(R Z7393 u52 52),Z4330,Z4330⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34855 ok34855)
