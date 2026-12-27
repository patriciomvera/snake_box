import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s25028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745187864) (lf 57349) (lf 57349)) (node (lf 1008894837821505680) (lf 9150593986731289870426) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 828755801064947750) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 109960357789828) (lf 8264979100320919928860) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915460010125) (lf 134702523875376) (lf 103915460010125) (lf 103915460010125)) (lf 53332287332425) (lf 3424565)) (node (node (lf 10805715081) (lf 12886310976) (lf 10805715081) (lf 10805715081)) (node (lf 12886417590) (lf 738665111585325064) (lf 12886417590) (lf 12886417590)) (lf 123710025212113) (lf 3187075)) (node (node (lf 120407194837147) (lf 7822284280641524072506) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295867593) (lf 6125012668180596998164) (lf 14295867593) (lf 14295867593)) (lf 7449927727) (lf 981884783653765174))) (node (node (node (lf 1597573) (lf 128656282812440) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1103490769484300296) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 101166881636400) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 112710479126669) (lf 8265123215508996046876) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 134703731114058) (lf 16040468655) (lf 16040468655)) (lf 1558297154224209946) (lf 3547567)) (node (node (lf 12013723795) (lf 954865381221548084) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 8781442887394336833544) (lf 12953559213) (lf 12953559213)) (lf 15772442787) (lf 13691314200)) (node (node (lf 103914654638235) (lf 9150485886046581620800) (lf 103914654638235) (lf 103914654638235)) (node (lf 13893181639) (lf 8191291198819703324692) (lf 13893181639) (lf 13893181639)) (lf 7047094321) (lf 1008922873824018516))) (node (node (node (lf 2483134469) (lf 15435874328) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 1103478675661520916) (lf 819750800901554310) (lf 819750800901554310)) (lf 941365585509941392) (lf 3326231)) (node (node (lf 647215) (lf 119852807651368) (lf 647215) (lf 647215)) (node (lf 105564995961004) (lf 5903624711100845686792) (lf 105564995961004) (lf 105564995961004)) (lf 15101305037) (lf 3391829)) (node (node (lf 116558232961156) (lf 1117002666804314164) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499311) (lf 6124985642184786214924) (lf 1499311) (lf 1499311)) (lf 127008828350631) (lf 819740903416971292)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (node (lf 14027399367) (lf 6125039693076896153626) (lf 14027399367) (lf 14027399367)) (lf 8121147495) (lf 94568469200920))) (node (node (node (lf 581639) (lf 864776894657495068) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 1103492970386636836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 186922882998354) (lf 3244321)) (node (node (lf 7600842271574581133446) (lf 14227767336) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 6493947543058389352456) (lf 1499191) (lf 1499191)) (lf 15101321423) (lf 3490145)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695649) (lf 6051252709085342334988) (lf 141300197695649) (lf 141300197695649)) (lf 66527500509225) (lf 11543863348)) (node (node (lf 35736342749213) (lf 1117015866581385312) (lf 35736342749213) (lf 35736342749213)) (node (lf 129206375243971) (lf 1044936279357980704) (lf 129206375243971) (lf 129206375243971)) (lf 2007229) (lf 109955994943512)))) (node (node (node (node (lf 548869) (lf 128655074705432) (lf 548869) (lf 548869)) (node (lf 1008911880453062800) (lf 1053968771272458330) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449747535) (lf 8560081975002093977638) (lf 7449747535) (lf 7449747535)) (lf 3482023)) (node (node (lf 352267) (lf 8265006121918684200988) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 134701986283568) (lf 846771849111306380) (lf 846771849111306380)) (lf 48933972287513) (lf 3522871)) (node (node (lf 14027071633) (lf 1671340) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 7305658325498614562824) (lf 16644571321) (lf 16644571321)) (lf 123709890896033) (lf 9060024331)) (node (node (lf 6862900449933387776138) (lf 109963645616186) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954875284611940484) (lf 6125039689778361270292) (lf 954875284611940484) (lf 954875284611940484)) (lf 131407411994799) (lf 981886982677020730))) (node (node (node (lf 1204363) (lf 981901273039798296) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1103509461182251016) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1044943977549987910) (lf 16040845519) (lf 16040845519)) (lf 3162383)) (node (node (lf 112711552966797) (lf 1053965468576776220) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433767) (lf 1103512764549021776) (lf 1433767) (lf 1433767)) (lf 122610245066907) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 1035930175722176564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953542839) (lf 1044936277747367944) (lf 12953542839) (lf 12953542839)) (lf 61029942616103) (lf 119855827861528)) (node (node (lf 103914654638229) (lf 1053958873922830400) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 720658409657204758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811091) (lf 1008926172627337306))) (node (node (node (lf 11074084997) (lf 837755296490520604) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1103509461987557396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1728595) (lf 3522841)) (node (node (lf 1302673) (lf 1008906378532012072) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 828743704423596040) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3178841)) (node (node (lf 30238650343447) (lf 14227767348) (lf 30238650343447) (lf 30238650343447)) (node (lf 21475369008) (lf 7305577262904345001996) (lf 21475369008) (lf 21475369008)) (lf 1044962122311188646) (lf 981870490002604060)) (node (node (lf 6375596055) (lf 9150566955237920948296) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147913) (lf 6493992588950267789338) (lf 128106595147913) (lf 128106595147913)) (lf 1693419988264484952) (lf 864776894657298456))) (node (node (node (lf 1630343) (lf 981870486713958428) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1103512761596231716) (lf 102815948431523) (lf 102815948431523)) (lf 14295916693) (lf 3211559)) (node (node (lf 3288473613) (lf 1117012562409111592) (lf 3288473613) (lf 3288473613)) (node (lf 12416639155) (lf 828750301493461000) (lf 12416639155) (lf 12416639155)) (lf 14967070927) (lf 3211631)) (node (node (lf 48930482233365) (lf 116560447045686) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033746499) (lf 828753600296828940) (lf 5033746499) (lf 5033746499)) (lf 15638249672) (lf 13691617419)) (node (node (lf 53330676293657) (lf 8265123246295321624660) (lf 53330676293657) (lf 53330676293657)) (node (lf 8043708269824413548682) (lf 8560226086891635212320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105583) (lf 15703801880)))) (node (node (node (node (lf 286739) (lf 954865381221548056) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1103458883646619656) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 101166210547750) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 1400971) (lf 7822320292945868685340) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 134704134553680) (lf 3288719399) (lf 3288719399)) (lf 66526963769369) (lf 3506491)) (node (node (lf 1543675923) (lf 14631141466) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 8191102041038283653128) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1153045214564941984) (lf 11543863320)) (node (node (lf 1286173) (lf 9150539925943575281722) (lf 1286173) (lf 1286173)) (node (lf 116561924391044) (lf 6125057704176870785044) (lf 116561924391044) (lf 116561924391044)) (lf 16040911023) (lf 1116998269764829248))) (node (node (node (lf 1597587) (lf 1117009263874179096) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1103478675124649996) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 1071984267011932264) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293455)) (node (node (lf 253969) (lf 13691617320) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 5682227753418909384712) (lf 35737416622121) (lf 35737416622121)) (lf 999920078253801626) (lf 3195211)) (node (node (lf 46732801155093) (lf 954868679756480564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581239) (lf 909801897425715208) (lf 1581239) (lf 1581239)) (lf 131407277777123) (lf 1105944)) (node (node (lf 6936696433977169445004) (lf 1053965470992695360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453641) (lf 738672808166719510) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 128657491288154))) (node (node (node (lf 1155205) (lf 1008892084880736284) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1103509462390210586) (lf 26940786663433) (lf 26940786663433)) (lf 14295916739) (lf 3277083)) (node (node (lf 1433739) (lf 12482723880) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 6124994647185017716744) (lf 12282388643) (lf 12282388643)) (lf 1576312652513886238) (lf 3490139)) (node (node (lf 10256632915856673923078) (lf 1117012562409111604) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559201) (lf 8191020978444014092300) (lf 12953559201) (lf 12953559201)) (lf 8121032807) (lf 109960223064104)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (node (lf 128107132035209) (lf 6125057710773940551712) (lf 128107132035209) (lf 128107132035209)) (lf 140754200461544) (lf 981870486713761816))) (node (node (node (lf 79790579942186610048679940) (lf 918834390011133980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 1103490771497566246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14967005335) (lf 3326247)) (node (node (lf 5435957257) (lf 1916968) (lf 5435957257) (lf 5435957257)) (node (lf 12416639127) (lf 720650713075810312) (lf 12416639127) (lf 12416639127)) (lf 53332690018385) (lf 3359091)) (node (node (lf 10330573015638421438472) (lf 8486484158687564480566) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1859779) (lf 5903633724897170210836) (lf 1859779) (lf 1859779)) (lf 131407411765419) (lf 1409163)) (node (node (lf 106113677910173) (lf 1053965472334872660) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027432139) (lf 7674593222366639472676) (lf 14027432139) (lf 14027432139)) (lf 2105593) (lf 1409048)))) (node (node (node (node (lf 1106053) (lf 128655745875992) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1103473177297993736) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 891803991590617126) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 1206973497100812292) (lf 8043735265026314502172) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 134703462678598) (lf 7449468967) (lf 7449468967)) (lf 12691900407449987383320) (lf 3440961)) (node (node (lf 10403094675) (lf 900819985864507444) (lf 10403094675) (lf 10403094675)) (node (lf 12550758555) (lf 7305703361494888349704) (lf 12550758555) (lf 12550758555)) (lf 15772475619) (lf 100064886702104)) (node (node (lf 18143888187405) (lf 9150593969139103825978) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736542807803314182) (lf 747678907909849108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449747505) (lf 1008916274136809483))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1103496267310956556) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085556881) (lf 1044949469739286608) (lf 123709085556881) (lf 123709085556881)) (lf 3211543)) (node (node (lf 385035) (lf 15704883240) (lf 385035) (lf 385035)) (node (lf 4362477609) (lf 6493884492663606050824) (lf 4362477609) (lf 4362477609)) (lf 14832853205) (lf 3211601)) (node (node (lf 117108525670533) (lf 1116998268757737524) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856863) (lf 5534689831825006821388) (lf 12550856863) (lf 12550856863)) (lf 131407277777063) (lf 136348502523928)) (node (node (lf 8117414155484147122316) (lf 1117021363334217792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333810761) (lf 792716003695263766) (lf 57730333810761) (lf 57730333810761)) (lf 1728691) (lf 15436177510))) (node (node (node (lf 1105927) (lf 11544002588) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1103509462792863776) (lf 57727649128485) (lf 57727649128485)) (lf 1728659) (lf 3490077)) (node (node (lf 1695879) (lf 128656282812456) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 8559964864919107715080) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101321435) (lf 3318163)) (node (node (lf 819742003734659206) (lf 16643981364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559265) (lf 6125012663782550487052) (lf 17248559265) (lf 17248559265)) (lf 66527500754985) (lf 123154362794024)) (node (node (lf 1302679) (lf 14631403610) (lf 1302679) (lf 1302679)) (node (lf 1486237360290619402) (lf 6494001599448057430048) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2105589) (lf 128653329661976))) (node (node (node (lf 79791760605869320014209030) (lf 7379535384781250838556) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 1103509463195516966) (lf 97318390292621) (lf 97318390292621)) (lf 14899888278) (lf 3244337)) (node (node (lf 9731940489) (lf 12215222326) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 828752500516749320) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401457315920) (lf 3424633)) (node (node (lf 85231410240267290920763402) (lf 8486511180285328752694) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 828744804740546580) (lf 14161633475) (lf 14161633475)) (lf 130857655943338) (lf 116557561364532)) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832771277) (lf 7453277329477995986980) (lf 14832771277) (lf 14832771277)) (lf 17249018049) (lf 105557411659800))))) (node (node (node (node (node (lf 90117) (lf 426008) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 126458467762266) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465227) (lf 828759099599880230) (lf 5436465227) (lf 5436465227)) (lf 3252619)) (node (node (lf 109960827576454) (lf 102265050841116) (lf 109960827576454) (lf 109960827576454)) (node (lf 846773498580123812) (lf 1103490772168654896) (lf 846773498580123812) (lf 846773498580123812)) (lf 66526963769429) (lf 3506485)) (node (node (lf 11879456905) (lf 1116998272247857216) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 8560027915313891016712) (lf 136352328261814) (lf 136352328261814)) (lf 123710025212065) (lf 3219847)) (node (node (lf 102814874558611) (lf 8265006138411358617658) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295834757) (lf 828747003763834900) (lf 14295834757) (lf 14295834757)) (lf 1648378493358686254) (lf 1008906381418037302))) (node (node (node (lf 1204359) (lf 1117002666804314136) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1103492968507588616) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 1044936280431722544) (lf 16040714443) (lf 16040714443)) (lf 3260685)) (node (node (lf 112711552868493) (lf 119857237147676) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 1103509465611436106) (lf 11745452199) (lf 11745452199)) (lf 122610379350219) (lf 3162439)) (node (node (lf 14161207443) (lf 981886979388424244) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 891813890416492552) (lf 12953559197) (lf 12953559197)) (lf 1053968771877191842) (lf 13691346968)) (node (node (lf 86322065875085) (lf 13691781184) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503794375) (lf 999880487445659668) (lf 15503794375) (lf 15503794375)) (lf 1657385142991847472) (lf 14228185172))) (node (node (node (lf 2483200005) (lf 1916952) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 134702523645972) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1008921229322190992) (lf 3408153)) (node (node (lf 81605370723245044590002182) (lf 123151745187880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 6051198663690790535176) (lf 97318457409680) (lf 97318457409680)) (lf 15101304989) (lf 3424597)) (node (node (lf 954848892909928580) (lf 1671220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499295) (lf 6272559594774731063308) (lf 1499295) (lf 1499295)) (lf 131407143297191) (lf 837755301926486044)) (node (node (lf 6375612447) (lf 9150539933640156676168) (lf 6375612447) (lf 6375612447)) (node (lf 15638012103) (lf 828750302701420570) (lf 15638012103) (lf 15638012103)) (lf 8121147447) (lf 85765396856856))) (node (node (node (lf 1122439) (lf 900805692213329948) (lf 1122439) (lf 1122439)) (node (lf 1342097980609806346) (lf 1103496268921569316) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1531272257522515988) (lf 3277089)) (node (node (lf 1187857) (lf 1008926169741606952) (lf 1187857) (lf 1187857)) (node (lf 1396180759362289702) (lf 6051252706886319079432) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 14967070927) (lf 3514795)) (node (node (lf 48930482233367) (lf 1053952276181876790) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197630113) (lf 6125039685380314759180) (lf 141300197630113) (lf 141300197630113)) (lf 136904835915977) (lf 100067101990966)) (node (node (lf 35736342732825) (lf 15436709990) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 7674737335355692335136) (lf 129207314784459) (lf 129207314784459)) (lf 1810621) (lf 116553870016536)))) (node (node (node (node (lf 155659) (lf 864793387331960856) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 891813892429758502) (lf 5302214727) (lf 5302214727)) (lf 3514795)) (node (node (lf 614411) (lf 105563585773596) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 1103509463866605616) (lf 846773498580074636) (lf 846773498580074636)) (lf 66526426865689) (lf 3359035)) (node (node (lf 14027202705) (lf 1008922876307046484) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 7453232278088559411208) (lf 1531963) (lf 1531963)) (lf 141302345375905) (lf 85770966892568)) (node (node (lf 8043492070650799079562) (lf 13691732026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 112163609395332) (lf 6493974571253223391252) (lf 112163609395332) (lf 112163609395332)) (lf 16040943823) (lf 1008908580441292858))) (node (node (node (lf 1335435) (lf 1008922871206674456) (lf 1335435) (lf 1335435)) (node (lf 11544076450) (lf 1103512759717183496) (lf 11544076450) (lf 11544076450)) (node (lf 1712209) (lf 1071965575314260038) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 15704752156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 134705744511064) (lf 16040452263) (lf 16040452263)) (lf 122610245001371) (lf 3293511)) (node (node (lf 1220629) (lf 128655343173684) (lf 1220629) (lf 1220629)) (node (lf 12953542831) (lf 7674737322161552801800) (lf 12953542831) (lf 12953542831)) (lf 57731273252903) (lf 119856096296984)) (node (node (lf 103914654638221) (lf 8265123235300205346880) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 8560009908611962896406) (lf 1646665) (lf 1646665)) (lf 679987) (lf 14630871130))) (node (node (node (lf 1122437) (lf 864776894657396764) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 1103512760522489876) (lf 26940786663461) (lf 26940786663461)) (lf 6107603027) (lf 3162395)) (node (node (lf 1433745) (lf 12214255656) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 666607517547266056) (lf 3959857203) (lf 3959857203)) (lf 8265136760400524181660) (lf 3277145)) (node (node (lf 84022336846697872777953286) (lf 1117009263874179124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475368992) (lf 7453151215494289850380) (lf 21475368992) (lf 21475368992)) (lf 1071984270166769830) (lf 10470121500)) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (node (lf 15638077641) (lf 738675007189975066) (lf 15638077641) (lf 15638077641)) (lf 206716307161192) (lf 900805692213133336))) (node (node (node (lf 1122313) (lf 1008892084880834588) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1103475378334548006) (lf 129204227498147) (lf 129204227498147)) (lf 14832803989) (lf 3227943)) (node (node (lf 5435957261) (lf 15033172008) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 7305631303900850290696) (lf 101717107957927) (lf 101717107957927)) (lf 1827023) (lf 3285391)) (node (node (lf 48929945329673) (lf 1053958873251741750) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 747674509863337996) (lf 1630403) (lf 1630403)) (lf 16644907208) (lf 116559776407636)) (node (node (lf 87045020344130017658339344) (lf 119860995244116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8634004080183119200394) (lf 1044923081460219936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2105567) (lf 136347495235608)))) (node (node (node (node (lf 548883) (lf 12482723864) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1103463281693196296) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 999900283486847014) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 1663115) (lf 109961632350236) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 134705745166440) (lf 7449485359) (lf 7449485359)) (lf 66526426767385) (lf 3350935)) (node (node (lf 1812111379) (lf 15033794656) (lf 1812111379) (lf 1812111379)) (node (lf 12685107371) (lf 8560036922513145774088) (lf 12685107371) (lf 12685107371)) (lf 9445746397716005126304) (lf 9060122648)) (node (node (lf 18143888236565) (lf 8265123232001670463546) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 1076488969238724782) (lf 954873081225707592))) (node (node (node (lf 1597603) (lf 1008926169741606936) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 134702523580428) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 936857580050448454) (lf 123709085573325) (lf 123709085573325)) (lf 3326223)) (node (node (lf 385041) (lf 116559775957032) (lf 385041) (lf 385041)) (node (lf 3288719401) (lf 5903588682303826657288) (lf 3288719401) (lf 3288719401)) (lf 990912328639266970) (lf 3244363)) (node (node (lf 46732801187861) (lf 981890277923356724) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581231) (lf 936823495189987336) (lf 1581231) (lf 1581231)) (lf 128108608643271) (lf 1138712)) (node (node (lf 8117288054694580748428) (lf 9150593972437638709312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 6494001593950499291158) (lf 57730333745223) (lf 57730333745223)) (lf 2007219) (lf 128657491320922))) (node (node (node (lf 11074183301) (lf 10469310492) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 1103478676466827296) (lf 57727649128487) (lf 57727649128487)) (lf 14295916691) (lf 3326235)) (node (node (lf 1695883) (lf 1008911876090232872) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 6493929528659879837704) (lf 12282388627) (lf 12282388627)) (lf 12913153249393756454942) (lf 3162463)) (node (node (lf 10256632915856606773254) (lf 15033172020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526449) (lf 8559955859918876213260) (lf 12953526449) (lf 12953526449)) (lf 7047274569) (lf 109960491499560)) (node (node (lf 10671579287) (lf 15705112648) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747592) (lf 6493992592248802672672) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140754200461496) (lf 1008892084880637976))) (node (node (node (lf 79791760533807327459983364) (lf 8043600157037493141532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695749628042) (lf 1103492970520854566) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14161600663) (lf 3162411)) (node (node (lf 3288604689) (lf 16643981352) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 8560009900915381501960) (lf 101717107859607) (lf 101717107859607)) (lf 53332690018337) (lf 3252619)) (node (node (lf 1269787) (lf 1053962171786674230) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 6051207677487115059220) (lf 13624729795) (lf 13624729795)) (lf 129207851638955) (lf 136350985707640)) (node (node (lf 123705863954589) (lf 9150593983432754987092) (lf 123705863954589) (lf 123705863954589)) (node (lf 121510062301387) (lf 747687704002871332) (lf 121510062301387) (lf 121510062301387)) (lf 2105569) (lf 15704883224)))) (node (node (node (node (lf 1138821) (lf 954873077803057176) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1103475376321282056) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 909818390100131878) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 1206980094371930122) (lf 116558702215196) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11879702699) (lf 1103509465343000646) (lf 11879702699) (lf 11879702699)) (lf 1794139) (lf 3473729)) (node (node (lf 12013707411) (lf 12214255668) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 7453277314084833198088) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504007363) (lf 102263641554968)) (node (node (lf 1279039888305635348) (lf 15704997946) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027736546106405347334) (lf 792714904183635988) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 860241) (lf 13422911560))) (node (node (node (lf 1409359877) (lf 15033171992) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1103509461450686476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709085524113) (lf 3227927)) (node (node (lf 385031) (lf 102258474123304) (lf 385031) (lf 385031)) (node (lf 11215908654132681310224) (lf 630578720528236552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14832853197) (lf 3244369)) (node (node (lf 85771907383428) (lf 954873077803057204) (lf 85771907383428) (lf 85771907383428)) (node (lf 1532087) (lf 5682263784414951669772) (lf 1532087) (lf 1532087)) (lf 128108608413863) (lf 85771235426332)) (node (node (lf 8117414157133615890572) (lf 13691846728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852041) (lf 101165136805910) (lf 48933703852041) (lf 48933703852041)) (lf 134155586912434) (lf 1917067))) (node (node (node (lf 73735) (lf 128654404452380) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 1103473179177041956) (lf 57727112224777) (lf 57727112224777)) (lf 14698569923) (lf 3522845)) (node (node (lf 1433759) (lf 123158993305640) (lf 1433759) (lf 1433759)) (node (lf 169328347856932) (lf 5903651732698609958920) (lf 169328347856932) (lf 169328347856932)) (lf 15101321435) (lf 3342687)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557171361) (lf 828747003226963980) (lf 106115557171361) (lf 106115557171361)) (lf 8121032777) (lf 1105960)) (node (node (lf 14966579351) (lf 1035947774753685594) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500754599946) (lf 828753601639006240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105565) (lf 1116978477548142616))) (node (node (node (lf 79174032212100) (lf 918836589034422300) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 1103512761730449446) (lf 95119232770189) (lf 95119232770189)) (lf 14094483606) (lf 3309873)) (node (node (lf 10805715085) (lf 128655075672118) (lf 10805715085) (lf 10805715085)) (node (lf 12282290327) (lf 7305649318299359805448) (lf 12282290327) (lf 12282290327)) (lf 1585320401457315872) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 126456051843126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 675621313871790100) (lf 15235375299) (lf 15235375299)) (lf 129207784521898) (lf 1138740)) (node (node (lf 123708011454621) (lf 123159932829786) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027432077) (lf 792723700276658212) (lf 14027432077) (lf 14027432077)) (lf 17248821441) (lf 109955995041816))))) (node (node (node (node (node (lf 155653) (lf 136347495333912) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 15705260122) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465223) (lf 7674638259462424887334) (lf 5436465223) (lf 5436465223)) (lf 3318163)) (node (node (lf 106507) (lf 9150422815860589019164) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1103492971191943216) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287332377) (lf 3522869)) (node (node (lf 14026940553) (lf 954873083708735560) (lf 14026940553) (lf 14026940553)) (node (lf 16644513974) (lf 6494001586253917896712) (lf 16644513974) (lf 16644513974)) (lf 141302345490641) (lf 3416479)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295867525) (lf 693635712381304852) (lf 14295867525) (lf 14295867525)) (lf 16040943847) (lf 12214951990))) (node (node (node (lf 1335431) (lf 1671192) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1103496267042521096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 936857586492899398) (lf 14966972615) (lf 14966972615)) (lf 3293453)) (node (node (lf 95118293049477) (lf 9150566931048665137180) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433771) (lf 1103512764146368586) (lf 1433771) (lf 1433771)) (lf 121510733373595) (lf 3211591)) (node (node (lf 12013756563) (lf 1008908577555300404) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 936849886690279432) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 116557292929048)) (node (node (lf 103914386186389) (lf 8265096213702441074752) (lf 103914386186389) (lf 103914386186389)) (node (lf 15503777987) (lf 6125039690877872898070) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 14228217940))) (node (node (node (lf 9463472261) (lf 16643981336) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1103490770289606676) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1008921229322158224) (lf 3424537)) (node (node (lf 1187979) (lf 426024) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 6124985639985762959368) (lf 105564995960976) (lf 105564995960976)) (lf 14832804045) (lf 3490133)) (node (node (lf 116558702747780) (lf 981901273039798324) (lf 116558702747780) (lf 116558702747780)) (node (lf 864793395251757214) (lf 6493920523659648335884) (lf 864793395251757214) (lf 864793395251757214)) (lf 1071984270166999238) (lf 900805696441352220)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 720660608680460314) (lf 13490512009) (lf 13490512009)) (lf 7986798647) (lf 819740897712504856))) (node (node (node (lf 1237127) (lf 112160655441948) (lf 1237127) (lf 1237127)) (node (lf 1342104577880973322) (lf 134701180977188) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 186922681647124) (lf 3326241)) (node (node (lf 1140957193) (lf 14630469672) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362289686) (lf 6125039683181291503624) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1827035) (lf 3539297)) (node (node (lf 48929945346057) (lf 13691699254) (lf 48929945346057) (lf 48929945346057)) (node (lf 9445602263833815416992) (lf 828750301761896460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136355080093896) (lf 102266125246522)) (node (node (lf 53328528777241) (lf 1917132) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314800843) (lf 891800693055733792) (lf 129207314800843) (lf 129207314800843)) (lf 140753864720572) (lf 123151745089560)))) (node (node (node (node (lf 286731) (lf 900822184887795736) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 909828290939273254) (lf 6375989323) (lf 6375989323)) (lf 3547567)) (node (node (lf 1155211) (lf 1053947876390469660) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1103512762401538096) (lf 1433647) (lf 1433647)) (lf 66526963769417) (lf 3391803)) (node (node (lf 7674638256168252833928) (lf 14228488276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 172627285393450) (lf 7674593206973476683784) (lf 172627285393450) (lf 172627285393450)) (lf 1153045214564942032) (lf 85771235328024)) (node (node (lf 8043618172539944263818) (lf 8265096210403906191418) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 116561655906436) (lf 828750302298767380) (lf 116561655906436) (lf 116561655906436)) (lf 16040943791) (lf 954868683179196480))) (node (node (node (lf 1597579) (lf 14227767320) (lf 1597579) (lf 1597579)) (node (lf 11074289796) (lf 1103463281961631756) (lf 11074289796) (lf 11074289796)) (node (lf 6510223439) (lf 114361558040656) (lf 6510223439) (lf 6510223439)) (lf 3244303)) (node (node (lf 7526974222789667537028) (lf 136349911810076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1958063) (lf 1103512766159634536) (lf 1958063) (lf 1958063)) (lf 999920078253867210) (lf 3342663)) (node (node (lf 29139004497941) (lf 1116994970222805044) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953542815) (lf 891787498916200456) (lf 12953542815) (lf 12953542815)) (lf 61029808136231) (lf 123154362794008)) (node (node (lf 121506840682637) (lf 119859653066816) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852103) (lf 6125057705276382412822) (lf 48933703852103) (lf 48933703852103)) (lf 1666396739890462770) (lf 1035947770123173978))) (node (node (node (lf 10000375941) (lf 954848888546983964) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 134702523662358) (lf 22542605918217) (lf 22542605918217)) (lf 1745107) (lf 3195163)) (node (node (lf 1695889) (lf 954865381221548072) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 5903633718300100444168) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3359067)) (node (node (lf 10256524826167014998022) (lf 1008926169741606964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926222913568) (lf 7674512144379207122956) (lf 175926222913568) (lf 175926222913568)) (lf 1071983720075411622) (lf 9060122664)) (node (node (lf 10805829783) (lf 1053965471529566280) (lf 10805829783) (lf 10805829783)) (node (lf 14027399305) (lf 828753601236353050) (lf 14027399305) (lf 14027399305)) (lf 206716307161176) (lf 112160655245336))) (node (node (node (lf 40134926016521) (lf 10469408796) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 1103478676869480486) (lf 129205167038635) (lf 129205167038635)) (lf 1098999269653364884) (lf 3260711)) (node (node (lf 2214731785) (lf 1035951066443415592) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 7453205256490795139080) (lf 101717107957911) (lf 101717107957911)) (lf 1826975) (lf 3309935)) (node (node (lf 48930482233353) (lf 8265123229802647207990) (lf 48930482233353) (lf 48930482233353)) (node (lf 1663171) (lf 1044936278015803404) (lf 1663171) (lf 1663171)) (lf 131407411962059) (lf 119858311290970)) (node (node (lf 87046200935750735069642768) (lf 9150566961834990714964) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058123378647646346) (lf 6494001601647080685604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1958111) (lf 109962706092056)))) (node (node (node (node (lf 548899) (lf 954868679756480536) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1103469878763061256) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 1044936279760633894) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 9887580933094851559428) (lf 9150485866255372320796) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 1103492972668338246) (lf 3154468903) (lf 3154468903)) (lf 12691792317210304249880) (lf 3375425)) (node (node (lf 1812127763) (lf 1917100) (lf 1812127763) (lf 1812127763)) (node (lf 12550824107) (lf 6494019600652427411464) (lf 12550824107) (lf 12550824107)) (lf 1153045214564843680) (lf 9328558104)) (node (node (lf 18143888236557) (lf 119859250413626) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027628456416746422278) (lf 6494001592850987663380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7449944145) (lf 1008916274136809479))) (node (node (node (lf 7158066364012550996100) (lf 14630469656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 1103490769752735756) (lf 56628003282983) (lf 56628003282983)) (node (lf 123709085573321) (lf 8560226107782356140102) (lf 123709085573321) (lf 123709085573321)) (lf 3195157)) (node (node (lf 647185) (lf 119858310889512) (lf 647185) (lf 647185)) (node (lf 4362477615) (lf 6051162634893771505672) (lf 4362477615) (lf 4362477615)) (lf 999919527894007962) (lf 3342667)) (node (node (lf 83417800140907063963435012) (lf 1008911876090232884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581215) (lf 8560226073697495678984) (lf 1581215) (lf 1581215)) (lf 128108608643239) (lf 126452897726488)) (node (node (lf 8117414157133615939732) (lf 15705047104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964745) (lf 828753600967917590) (lf 48933166964745) (lf 48933166964745)) (lf 1859795) (lf 15033491552))) (node (node (node (lf 1220741) (lf 128653329760284) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 134702523744288) (lf 57727112241161) (lf 57727112241161)) (lf 1794259) (lf 3391773)) (node (node (lf 1302663) (lf 1008916274136809512) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 828744803935240200) (lf 12550824099) (lf 12550824099)) (lf 1576312652513787934) (lf 3211615)) (node (node (lf 12282159251) (lf 1117015860944044084) (lf 12282159251) (lf 12282159251)) (node (lf 12953526433) (lf 8781316788803793485836) (lf 12953526433) (lf 12953526433)) (lf 7047274537) (lf 116557292929064)) (node (node (lf 1302683) (lf 136352864600136) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 7674584212968361459744) (lf 1663051) (lf 1663051)) (lf 136905574121656) (lf 10469212184))) (node (node (node (lf 79791760605864921497911300) (lf 100066027552796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 1103496269055787046) (lf 97318390292645) (lf 97318390292645)) (lf 14966907031) (lf 3195179)) (node (node (lf 5436088337) (lf 1409076) (lf 5436088337) (lf 5436088337)) (node (lf 12282388647) (lf 6125057697579801018376) (lf 12282388647) (lf 12282388647)) (lf 53332689952801) (lf 3375481)) (node (node (lf 50031738724379) (lf 9150566945342316298294) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 6124994653782087483412) (lf 14161600707) (lf 14161600707)) (lf 130857656139978) (lf 100064886702132)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832738507) (lf 8560036937906308562980) (lf 14832738507) (lf 14832738507)) (lf 2105537) (lf 136350985551896)))) (node (node (node (node (lf 1204357) (lf 1008916274136809496) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1103478674856214536) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 936839987864404006) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 95117487743109) (lf 1053958871506911260) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 1103512763877933126) (lf 11879702695) (lf 11879702695)) (lf 52232909840411) (lf 3506497)) (node (node (lf 14161191059) (lf 864793387331960884) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 792708307113869320) (lf 12685107373) (lf 12685107373)) (lf 15504007331) (lf 102263909990424)) (node (node (lf 1279039888305586188) (lf 136351925076026) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736546106338197510) (lf 101165002588180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 860209) (lf 116561923891284))) (node (node (node (lf 2483101701) (lf 128657893621784) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1103472078591655956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1008921229322191048) (lf 3277079)) (node (node (lf 385055) (lf 13690634280) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 5534689829625983565832) (lf 106114751783085) (lf 106114751783085)) (lf 14832853149) (lf 3260753)) (node (node (lf 954848892909928580) (lf 1008916274136809524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532079) (lf 5903624713299868942348) (lf 1532079) (lf 1532079)) (lf 131407143526599) (lf 94568470110236)) (node (node (lf 1302559) (lf 1117004871196672072) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 1044917583902081046) (lf 57729796874249) (lf 57729796874249)) (lf 2040053) (lf 16644137080))) (node (node (node (lf 188423) (lf 1116987276057837596) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 1103478676735262756) (lf 57727649128457) (lf 57727649128457)) (lf 14698569875) (lf 3178785)) (node (node (lf 1695903) (lf 1671208) (lf 1695903) (lf 1695903)) (node (lf 169328347856916) (lf 6051225685288554807304) (lf 169328347856916) (lf 169328347856916)) (lf 15101321423) (lf 3408225)) (node (node (lf 13745439023113) (lf 8043645207327418089526) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557105825) (lf 7453178237092054122508) (lf 106115557105825) (lf 106115557105825)) (lf 8121032745) (lf 1138728)) (node (node (lf 1826975) (lf 128657491853402) (lf 1826975) (lf 1826975)) (node (lf 120410416455883) (lf 747685504979615776) (lf 120410416455883) (lf 120410416455883)) (lf 2105533) (lf 3489988632))) (node (node (node (lf 900799099506311300) (lf 7822257242551085383708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1103478677137915946) (lf 103915728511141) (lf 103915728511141)) (lf 14899789974) (lf 3375413)) (node (node (lf 11879456909) (lf 12483657786) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 7453223270889304653832) (lf 828762948696850582) (lf 828762948696850582)) (lf 1585320401457250336) (lf 3506553)) (node (node (lf 85232590957989897410068490) (lf 15704965174) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295834819) (lf 5903651739295679725588) (lf 14295834819) (lf 14295834819)) (lf 1071985919098699946) (lf 837769595577647158)) (node (node (lf 123708011454609) (lf 8486511200076538052698) (lf 123708011454609) (lf 123708011454609)) (node (lf 14832738445) (lf 8560081973902582349860) (lf 14832738445) (lf 14832738445)) (lf 3187075) (lf 116553870114840))))) (node (node (node (node (node (lf 286725) (lf 12214255640) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 136354072559706) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6376005711) (lf 792724799788285990) (lf 6376005711) (lf 6376005711)) (lf 3449251)) (node (node (lf 221195) (lf 7822284264148849655836) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 1103496269726875696) (lf 846773498580123788) (lf 846773498580123788)) (lf 66526426865737) (lf 3359031)) (node (node (lf 11879587985) (lf 13423181896) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 828753600028393480) (lf 136352328261814) (lf 136352328261814)) (lf 123710025113761) (lf 3383707)) (node (node (lf 120409073885339) (lf 9150449853951027707962) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561924391106) (lf 6051252713483388846100) (lf 116561924391106) (lf 116561924391106)) (lf 131407411994831) (lf 954865384912748602))) (node (node (node (lf 1597575) (lf 15705145368) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 134699301928968) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 108863999901766) (lf 16040714439) (lf 16040714439)) (lf 3326221)) (node (node (lf 112711552835717) (lf 123155772080156) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 1103509466014089296) (lf 16040452267) (lf 16040452267)) (lf 122610245066955) (lf 3227975)) (node (node (lf 14161240211) (lf 12482723892) (lf 14161240211) (lf 14161240211)) (node (lf 864795044787617948) (lf 101164197281800) (lf 864795044787617948) (lf 864795044787617948)) (lf 61029942616135) (lf 116557561364504)) (node (node (lf 88521223348365) (lf 116561118134336) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 828750302432985110) (lf 15503843527) (lf 15503843527)) (lf 974899) (lf 128657088667732))) (node (node (node (lf 10000343173) (lf 85765396955164) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1103496267847827476) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1008921229187940496) (lf 3490073)) (node (node (lf 1187975) (lf 136347495333928) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 6493920521460625080328) (lf 105564995944592) (lf 105564995944592)) (lf 14832803997) (lf 3539285)) (node (node (lf 1237015) (lf 1008922871206674484) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 828743704692031500) (lf 1581121) (lf 1581121)) (lf 1071984270166999206) (lf 954848892238331932)) (node (node (lf 6375596059) (lf 8486484168583169130568) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035271) (lf 6125057707475405668378) (lf 128107132035271) (lf 128107132035271)) (lf 2039929) (lf 837755296490422296))) (node (node (node (lf 1368199) (lf 954848888547082268) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1103509463061299236) (lf 129204361732267) (lf 129204361732267)) (lf 186922882998292) (lf 3162407)) (node (node (lf 2214731789) (lf 1035947767908483112) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 6493974564656153624584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967070879) (lf 3359079)) (node (node (lf 18143619751945) (lf 128656552149046) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 720652912099065868) (lf 1597507) (lf 1597507)) (lf 16644907238) (lf 109962706640968)) (node (node (lf 53330676293661) (lf 16644669560) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 936836689329520672) (lf 129207314768067) (lf 129207314768067)) (lf 17248936159) (lf 327704)))) (node (node (node (node (lf 548875) (lf 112162668757016) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 16644915320) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 936849888703545382) (lf 7449731147) (lf 7449731147)) (lf 3383707)) (node (node (lf 1269899) (lf 9150449837458353291292) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 134703463465030) (lf 3288719403) (lf 3288719403)) (lf 53332287234073) (lf 3440955)) (node (node (lf 1204243) (lf 1117009267364134996) (lf 1204243) (lf 1204243)) (node (lf 172627285393434) (lf 747672310840082440) (lf 172627285393434) (lf 172627285393434)) (lf 1013431976714698912) (lf 9060024344)) (node (node (lf 8043618172539877081226) (lf 116560715481146) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561924341892) (lf 720657310145576980) (lf 116561924341892) (lf 116561924341892)) (lf 16040911055) (lf 981890280943468608))) (node (node (node (lf 1335443) (lf 128657088217112) (lf 1335443) (lf 1335443)) (node (lf 11544076420) (lf 1103472078054785036) (lf 11544076420) (lf 11544076420)) (node (lf 6510223433) (lf 1044949475108126800) (lf 6510223433) (lf 6510223433)) (lf 3260687)) (node (node (lf 7527046280383705464964) (lf 11543150632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 5460866824533992112136) (lf 1450033) (lf 1450033)) (lf 999920078253867162) (lf 3162443)) (node (node (lf 46731190542357) (lf 900825483422728244) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581243) (lf 8560181037701221892104) (lf 1581243) (lf 1581243)) (lf 108203214755541699262988326) (lf 123151744958475)) (node (node (lf 103914386137229) (lf 9150566950839874437184) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 6493992586751244533782) (lf 57729796874311) (lf 57729796874311)) (lf 2007267) (lf 1035947770391609434))) (node (node (node (lf 11074117765) (lf 981870486713860124) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 1103509462121775126) (lf 57727112241189) (lf 57727112241189)) (lf 14698586323) (lf 3244315)) (node (node (lf 1302667) (lf 981886979388424232) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 6051207670890045292552) (lf 12550856883) (lf 12550856883)) (lf 12913153249393756454942) (lf 3391835)) (node (node (lf 10256632912558071889926) (lf 14630469684) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953559225) (lf 666609716570521612) (lf 12953559225) (lf 12953559225)) (lf 1908841) (lf 105562176487464)) (node (node (lf 1319071) (lf 9150593976835685220424) (lf 1319071) (lf 1319071)) (node (lf 15638012041) (lf 101165405241370) (lf 15638012041) (lf 15638012041)) (lf 206716307046488) (lf 954848888546885656))) (node (node (node (lf 40134926082057) (lf 1116978477548339228) (lf 40134926082057) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 134702523793446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14967005383) (lf 3309863)) (node (node (lf 3288473609) (lf 15435874344) (lf 3288473609) (lf 3288473609)) (node (lf 12416639143) (lf 7674566185375712411656) (lf 12416639143) (lf 12416639143)) (lf 1843297) (lf 3457393)) (node (node (lf 10330573015638421454868) (lf 119858981978166) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1728707) (lf 5682272796012252938260) (lf 1728707) (lf 1728707)) (lf 131407411962027) (lf 123156846174304)) (node (node (lf 87046201075363972919787536) (lf 123159530176596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478159274122) (lf 828753601907441700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17181819102) (lf 116559775957016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1103472077786349576) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 1071957877524906022) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 9887580933094851559428) (lf 13691486236) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 1103496271203270726) (lf 7449468971) (lf 7449468971)) (lf 12691900403601361141784) (lf 3408193)) (node (node (lf 10134659219) (lf 16644407416) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 828759097586614280) (lf 12550824091) (lf 12550824091)) (lf 1153045214430625952) (lf 100064618266648)) (node (node (lf 15944730714125) (lf 123157785346106) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 828753600833699860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449944113) (lf 1008916276754251848))) (node (node (node (lf 1089541) (lf 1035947767908483096) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 1103492968776024076) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556937) (lf 1044943972181147718) (lf 123709085556937) (lf 123709085556937)) (lf 3162391)) (node (node (lf 253963) (lf 1409064) (lf 253963) (lf 253963)) (node (lf 35737416572945) (lf 6124949611188743929864) (lf 35737416572945) (lf 35737416572945)) (lf 15101305051) (lf 3178833)) (node (node (lf 117108525670547) (lf 12885426228) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856879) (lf 1044909887320686600) (lf 12550856879) (lf 12550856879)) (lf 131407277777095) (lf 15704612888)) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 747680007421476886) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 15435874315))) (node (node (node (lf 1351813) (lf 1116978477548240924) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 1103492970118201376) (lf 26940786647049) (lf 26940786647049)) (lf 1728707) (lf 3440925)) (node (node (lf 1433735) (lf 13422362664) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 675614716802023432) (lf 12550824083) (lf 12550824083)) (lf 1576312102422429726) (lf 3277151)) (node (node (lf 12282224791) (lf 1916980) (lf 12282224791) (lf 12282224791)) (node (lf 12953460897) (lf 6051225687487578062860) (lf 12953460897) (lf 12953460897)) (lf 66527500755017) (lf 116557561364520)) (node (node (lf 14966579355) (lf 14228750420) (lf 14966579355) (lf 14966579355)) (node (lf 1486230763019452426) (lf 738678305724858400) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1153058410180968632) (lf 1035913683047514136))) (node (node (node (lf 79791760605869319544422404) (lf 7084387479601361141788) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511147) (lf 134701315194918) (lf 103915728511147) (lf 103915728511147)) (lf 14899888326) (lf 3309867)) (node (node (lf 5436219409) (lf 136350985551924) (lf 5436219409) (lf 5436219409)) (node (lf 12282388631) (lf 6493992579054663139336) (lf 12282388631) (lf 12282388631)) (lf 53332287299617) (lf 3408249)) (node (node (lf 50031738740763) (lf 123157516910646) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 6493929535256949604372) (lf 15235342531) (lf 15235342531)) (lf 130857656139946) (lf 102263909990452)) (node (node (lf 106113677893777) (lf 15705210964) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758980237) (lf 828759099465662500) (lf 13758980237) (lf 13758980237)) (lf 17249018081) (lf 102258474123288)))) (node (node (node (node (lf 1335429) (lf 13422362648) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 134702523547656) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 1044936280029069354) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 95118293082253) (lf 9150539909450900865052) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450159) (lf 1103496271471706186) (lf 1450159) (lf 1450159)) (lf 1558297154224275482) (lf 3522881)) (node (node (lf 10403111059) (lf 900822184887795764) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 8560081958509419560968) (lf 12685107357) (lf 12685107357)) (lf 15772442819) (lf 109960223064088)) (node (node (lf 88521223397525) (lf 109964048269376) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490512067) (lf 936830092259754004) (lf 13490512067) (lf 13490512067)) (lf 663601) (lf 1671303))) (node (node (node (lf 1409392645) (lf 1117015860944044056) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1103473178103300116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8265082710607389065360) (lf 3293463)) (node (node (lf 647199) (lf 116553870114856) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 5682263782215928414216) (lf 106114751766673) (lf 106114751766673)) (lf 15101305045) (lf 3342673)) (node (node (lf 116558702747794) (lf 13422362676) (lf 116558702747794) (lf 116558702747794)) (node (lf 1532063) (lf 6051198665889813790732) (lf 1532063) (lf 1532063)) (lf 131407143526567) (lf 85771235524636)) (node (node (lf 2214846491) (lf 8265096218100487585864) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 6051252716781923729434) (lf 57730333745161) (lf 57730333745161)) (lf 2007253) (lf 85764591550488))) (node (node (node (lf 319495) (lf 837755296490618908) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1103490771363348516) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 3211553)) (node (node (lf 1695919) (lf 981901273039798312) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 6125012661583527231496) (lf 169328347742228) (lf 169328347742228)) (lf 1843423) (lf 3440993)) (node (node (lf 48929945346069) (lf 8265042165009354391606) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288670369) (lf 693631314334793740) (lf 106115288670369) (lf 106115288670369)) (lf 7047028777) (lf 15704612904)) (node (node (lf 1318945) (lf 15034056800) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 101165807894560) (lf 129206509478091) (lf 129206509478091)) (lf 2007261) (lf 105557411561496))) (node (node (node (lf 900799099506311300) (lf 8043618171436002656284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1103509463463952426) (lf 97318390243469) (lf 97318390243469)) (lf 122059885166742) (lf 3391797)) (node (node (lf 14026940557) (lf 954868685662224448) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 7674584199774221926408) (lf 136902151184567) (lf 136902151184567)) (lf 1585320401054597152) (lf 3539321)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867587) (lf 6051225691885624573972) (lf 14295867587) (lf 14295867587)) (lf 1957999) (lf 954863185889493046)) (node (node (lf 864779649745649808) (lf 1053965472737525850) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 990906280989769868) (lf 1044936279626416164) (lf 990906280989769868) (lf 990906280989769868)) (lf 3195139) (lf 119852807651352))))))
set_option maxRecDepth 524288 in
private def p25028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31960248c6499e704146794c3b80ce30ea6bac5f30bc935ce1568d10998301946604d7182da07b26b7c1cd19a301946684d6d8a3e00d230ac6150de619e415d492b9a4224aa0d9c065039a05620d8c1b30bc606c2660c0451981341e02280f9130d099604482648d6b1a4c35a4cd98092324a325c7010c95025604280e900820252314c0f30116341c27b8cd90c5135ae07e82c49ad300c41c74d67811e075c6ac4d65823200d26b1c1cd01c118be1d1847a8187030c31786eb0dae133a6b0c063009201fa6afc62f0185341e2018d069abb0f2403f4d5b821610640704d598216355e20d80e09aab1a8c3084d538c9a1a926a8c36907b5353e0858d4a9a9b1a94358c7030d61352e048829b01c11a9e02d80c30c521c043088075000e08ba316c0c30c5218b438086f30c221a9c039800907290fbe04983ee9a93019c14e80e09a8f00e404c4d3f81de102c69f4d458806016c1b483b1072d35066a080c29a87016c1d8839a9a8318b468580748c6718cc061414d80b605840a64d3f84ba0edc301c05b0c0534f631480c2845f08bc11e4d3b80b6093401e807099eb05840768251052219ba667c347058919be02d8cf50db219bc11d8011000e333a67ac05b0c3218fc67a4d398c76193a66ec09119b934de10a82869a6b045c68746ad8d261ab2699c1a7191d34c613d8d2f842a08a2315c62b01853176061843118ba18a2696cd23069933961098ce49a57016c072809500e634a668586208ddf019c377426181120982346c7050d19347e07e8d1e9a4f041c16246778d7e1a4c31346258cee1b643124d25853a0b1267cc08d01fa09fc67c4d238df21a62690cd21025a04c444e4d21905e04cc3ec4d1f84fe0b0a68ec29d048132ee225848b1975182e30586c48ddf0a7437746cf8e0a1b3a68dc5c30b960b8c129834899630ae41a4468b99621a2a37cc6fb0df118c631880c28d831c143604d1985960b7268bc3490c1f183c3454d1585960b6a662c0fb1989344e165830f0d161c1c37a85ca9a231074070460581f21812687c06503b20bc40ac4d0585963412339c7010ce519ae379866a9a1b1984685c6f30c29342602e814c99d701746754d0781ee030a682c2db1a0732b41874d018e0e1a2a67fccb50b9501f6023807c8c3f1c0c30f4cf9809e02aa674c08900be084467c82630cd219d638186748ccf017c67c4605811a011405545fd8cce19bc2fe86050c221aac6744cfd8c5a030a301c0c30c5218b42fe86030c221a9c674cce900e933ee37986a699f3084411e4cf786d20e7267ac071000a052a679c04918d901ee023807a99e3024c677c41701c133b667680c28c771bcc31d4ced8c5e32040a54ceb818618b4301863b02a519ee302867a99d300241cb4cc5811a069c66246378e0218da66ac05d19a9339e02e803d01da0584663c0710186331c3084ce58552019c17782408ca31bac3284ce3868e07aa665cccb0ccd33860e2814a99bf1c04333464d8e06193266ec21504e51a8e38086a299b7030c31686030d4e0e5266cc5fd19af19740f6418d811e063266ac11519a7030c31686030c760532668c11702b118f631e86eb0cd9333e0a58071199b18dc665c7010c2118d6381863499931814337422f8cde030c3028630845708ac00f822e998f1c043144cc5809a02aa661c06705521bbe10982408103018c04046098c121bba62bc04b18ad3306080807a831f023c0c74689872611ea306c60d0d1132b6656868a8ba716fc2e94cbf843a087c2dd4cbd8b7a158c2e84cbb88c632e636285cd0c17182c37e4cb782ea066a652cca50d1532d637b867f8e0a19fa303c6f90c0e1a641a442ff8b7a17e417f85d28d2b31ec01a460f8c1e1a52659c1e9069532c6307869506951a1e3838686995f079c1a546818d020d2c3038698995b1c1c33e4cab8cae1b0e37d86c2995304942dd46478c16191a653c6d10dc61a42366c7070d99329638386f4994732742dd4ca18cae327e37d8680993b00bc0188522989316bc6244c9b8646179264cc2a504dd111e37c86fb0dbd10f621e80cd088d325e18d8091042a0a941384c9588ea11bc0944c9380c6040c03d4c5b86e6316a648c093083e0dcc1f74c8f822e04ea646c9e70aa2278a595cb2b16660ebc5964b2b965e2cd41d98b2a991704ec017822c99130c7418d4c878bea321619085e4965f0ee41d68b2e80fb018c080807c800300240028001080a0eb41ca814d19071aa4640c6eb0c7931fe1d48c7d8a6616ea06cc0d301b200d263dc217043216ea63cc101039a07fa63bc42901c131d626083fe98e716d423c45d78bf2175a638c101039a0802637c101130f018c03d46d38e021b4a104c1170279080e10480c90405240e481831d130d31b603183d100fd31ae2de85d298d3141c633c41b08893196031810300fd318e03183cf00fd3186083835f0589317e21886a318bb1c0435b4c5b8126107c1f4450b8a1614242f245058a0a14042f2450383a207fc10085fb0a06179262ac09306da315262cc41900d20f041b583a898af018c08283cd00f931561f8841707d1314e2e184910b9931462d88c4f8992313619285e4989716c4624c323188f13242f24c45843609ba621c5431875310621a843b01c130fe093818a88a7170c2e6445188a2114c01a4c3d859a0c3261dc21b054609224f0c42f13c1) (q (ReplayFast.packedGroup 6 0xa6c13a821504dd3a6e0e7829f06ae0d1274cc44b093d0e7e1cf80349d1b01947464e979cfa0384047831a9d230c1c0e78e909d2b0da420583b51c2338441ca4e93969e059459c4e91840e17dc747c30118d53a36034847c9d17109c2f74e89821203ec5a64e1d880a0ec470e839a9d0f014c0a042498a8609220bcc1c5022a05e2742c3bb0e013a0e0728039012d3a0631c861f1bb139fe078840319a539f604882a501c139ee10882629cf331545a541ab8356179273bc125062e13940c74e758222045459d4e7389be11e2738c125031d39be34b834a99a701746694e6d80ae08b2735c057006939a62f985ee9ccf146c2dd4e65857e0c8405182869cc70a3c10782629cc3104c29383968723107c1c84e5f83aa0c6415283449cbb0c6464c42c781fa02ba160c2c701960b0272dcc9f0d3139661418287035a0a0272bc4c9015206ea72ac55d1189394e2fc85e4828b04640c4413f828a007409f439186e60ea21c3c38700420e42728c0ff015d393e02883f706da0e22726c4b9089e11b2725c5fb0a193926226846c8d1f1a3c64f8d189c8f09b46444e4589760f8c2564e438dba1b7c36086f908c616942e64e4185ba169c2e64e3f8906118271ec1871c7711542574e39863a179271bcd23069507ce0fc81f301c138d615685928da309b42bb44a18da21282719c2cb062138c610a82709c5f017c3558cfb199233f4006823c9c5b023407d80e09c5712ec2594e2980a202b2713c0530459372e0848dca9c4b187c3524e2384ba38861b483b71c3f0e5c70ecd5500e9386e0e881091aad386602e87031906054a70bc199012d385628c85749c27130c0dd4e119aaa01ca707c0450159383608f81b289c7138c705c455095938260e9811f031114562548c3e8a1f14542ed850e98c7012c6314e0783a60562702c455096e13642564e038232072c0cf81889c0306240c68127095937fe0e68357040d37f608582c29bf700f403a4d6d8a4235b26fcc53d0b7537de29185ba9beb131c2f24df38bee17926f8c4df0a1937be176837586ee0dd42dd4ded8d5a0e52665cccb04790d8e14f83531bc90d760d68ded06c60d742f24ded8356142c16282c701be02a42214deb88320ea26f4c141098e06da6f3c20d1a76332c11d4c6f809631ba6f2c10b0589378e1e183a89bc3101c3574ddf80ca07640704ddd8a0e081a6edc1db02b137660cb80969baf0d4c1a24dd5803a261a6e9c2a10585358e0328d629ba3036c0ff4cf599ea01ca6e7c357053e349a6e6c29719f9372e28382049b9313142f24dc7853e0b12196c32d01c1371614f81dd1ab131de0ee8c769b8714642bd4dc189ee10c26dfc325051135ce0ec80651ae536f60f68dbb812e187c32f4db99af20e3263bc2ad18ed189601c80e50c4936de165830c9b6b0b841a24c6d820a31b26d9c4c508d936c627b81ec9b5f31ec1164dad883210fa140c2810bc936ae019838a9b531abc31986110d5a01d4682c009072904d6682813499af1abc66b4da78322050a6d2c21119be19cc11d826105c2368e18583449b43342c03a4d9f884e0dac1d44d9d868a366e15685ee9b33142c1034d9786aa0c026cac1c5022a34226c9c42701c136461b583c30719363e35b84309b1b32046844ce3807606fc03986170c02338c1804d8b87862cba670c63719c1362608e85ba9b0f0c2c1a383449b0b0dac1c54d8381fe0fec0574d8186d60e32312c0970c4a098a6bfc63b1a1135f631c8d7b8c3e02626bcc37106df0dbc2dd4d77838e1aba6aec071199a33826adc5f118d535462f984df0bdd351e0388d3f8c2218dc6844d3d8d0e19f2695c1011a27011c4c34cf7879e020267ac61319d3187c04b4ce78cda32040a94c8b822a054a117c05f045d31fe2e18d12965f01a463f4b2b811634fa2fec0610bf91c1e0e08ce68e0b022c6a84703881a33da380c0851a551bee2a78b2a8de7014c64546f180d23572376c0691ab505360e0814c8dd7070467a46e7810a351a371c29519d11b861dd8b2e80eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c4179810e05e211dc05f04750266042809884c70224131417b810e05ea0bec08702f90e660308398872f01841cb43d781160f5a1cac06107290e76030839c873701841cd423f80be08fa11ec05f0479054e02e8152829f01740a7415180ba05420a5c05d02950f6604583d8812f021404b409b810a026a1edc08b07b501ee032807a8c8b1bec32246558e0a195200bc6f3002d1abe3808d3c8d431c04357469f8d421a7a342c6a10d09196e350865a8c931a8432446db8dc61b82368c6e30da11b1637186c48cb31b8c32c45ad8e0e16b236cc7070dcd1a4e34986da8d7f1a4c35f46d78db21bb2365c6eb0dad198e37586ca8c031bac33145ff8e0617fa2d6c6f10b59005e30080168bff17fc00b4ce1822a01746704d1d80ce347264cc0911931175e2de85d698d3042463443e981260fa2057c08d015d310e0338c428483019c12043eb81260faa1f6c09307d909260338248848b019c122424380ce090a123c067048d09ce048827284df02441374271812209c2622c091188917462de85d088db16fc23643a980d20ea20acc06502b1020e0318082815b023405640ab811a02aa03fc06300fd17562de85d4987f023c61f418b811e062a0c4c08f0311) (ReplayFast.packedGroup 6 0x1940318b0f176e05845ee4ef78f420502778c06700ca018c7788ad102d62dd2778c06700c605940af8ac4975b019c032806315ea05945d647a180d201943cbc44d08f51e4e3c98489090a1e5a3c9c7a1091e1e4a5d3c0d5018e01947788ef902ca05b477b8ba69df33bc406a80c700ca2eec0b08ef717bd3bc606a80c71de23bde76282069de33bc40328063164e058c56a4ef39dde3bcc564806500c63bd60ad8ad49de701947778ef180c62ba2777ceef02c2059c5bc4eef971a05745d34ce799ce08fa3acc75903d21d3a58fc24b163d395e1928e569ddb19fc16e4c9f8222334a36fcc9f0dbd3bae2f885d09dd3035c06382c49dcf3b8c68c4bf784a209345fb4ee1845e3b5e00a839c9da30064012822c9d87178476b4e738c2e1aa41d88395001201ca72cc5710ae61512666cccd02a1370e148822e8bfb17f411e42258b6a16e41124da1897a06ea6b4c29904791ee62188da10d75011602287b881b303641d44ccb884e0ea2645c5190af9321629d8ebc98a70db41f444a98952063a623ccbf04812f3e18f8c4682fb12740be4b8b838a322a5c2c45706f616ea5c1c295047d2dbe25d83dd09c51ee607c807e8f5338dc2e7451383fa10e4289476789be35442f987471d9e1d9c2868d6f05ee11342df84771bf231623c1c1f30f051e763ce87a90faa04c444d47a9825a04cc416479d900621b409789488f17019c121802b01c11e2622685ba8f0f17ec64247858ad217422d2c5a50b4e3b9a3c1c4c30a251dfe22a84ad072211fa3b9c1cf1cf91dbe19280a9050d1d7600e8d688baf024c0488dc285cb0b9476285670eba1ee42eb80d1005609041728785046e30523b6c5f90ba11d961d185488baf1d04172854f0bae1ef2388c7110ec91dae66580748e231c443b985f905ca31aa3b4c093011e12f42584767889a39ca3b1c093011a00b400d877e8ec30234014801b011e05040dc473d89920ffa388c7630e221daa391cb8d170606545a34719896e1c8a388c76305ca1c543b68711098e12fc39e81750ec11c4638a876d011e1c4438c873d02ea2f3c249876707021da23b0c73d0e22033c062808f0ede08040f28bc28e33023404783230e3206e43b7812b18a61d843c0c6f70cfe3462172c2e506091dae3b08711059a1dac245813105ba1a0c34286c50dfe118c629844b1da11dfe1ff843707191df634286ff0b991de61908777811a02441434775859204b416e475785920b7238cc323011a023c38c4749889a18ba3a3c4bf1c911d0e5c38195167d1d062ae875c8e47024c04784db09611c762ae85ca8e33130c0fd81b685cb16f42fc82e5064637a40fd87190e3a1d841af83230122396238ec3231bd207ec1af85f90b7a37d404680290036024404781410372132425e82870eda0b24391871d0f0e1e2c39fc13105ba3b8c39d47238e7e1c8c3b7473f9a321dac09887108e471cfc39181310f391cfe39186830d8a1dac39dc4850e4f112c2314719811a00a400d808f0efa1c643ba878305961c9c16e86830d8a1cec0a0877f0372121425e846308961e0239dc5bd1be91c9e046808f025604c40dc84c70efd0b96015802905b217e476e82e501a600b42de844d08f6362c2e847158126023c25c8ee085cb00a400d813b018a261c76e808d011e1c34172877d0e321d043ba877f05960b7434186590d8a1c543938eeb0126112c3c08e051dd21e0a393c741019e031404981df0402066c0ba8e050f011c561aa8b6e8e1b1c3439d871502661c9a39dc12f025a1de2386c70d0e7e04c43a342e585ca00a400d813b01a200ac1208edd019e03143a3873b1dda080239dc7570e4e031400d8987011a023c5b7878902c6058456542e58052006c09d80d10056090406289871dba1ddc3a1870d0e7e1cec16682dd0cfa1a0c34386c506aa1e241728abd02c6118c2258ec30e910b96166816102da0b942d284628f132e24560825106a62e2a3bbc029003604ec06289871dba1ea438e877705920b7434186c5170a0d54049808d011e2dbc702878908963bae231816302ca2b025c2c71d019e03143c582011dd11ea6014801b027603144c38edd019e02340478ec31dd63bb41008b6f170a05d477487a8970b023c55f816517092dbe5b78b39032a2dc2776cedd0bf2034c01685d11aa2137c1aa847d0a1e14dc1e383a89dd70b3438a872b1a070b740ba8d029dd312140f28b8e9dcf118c772c2dd1dc71a143634de9811a00a400d808f1bd206c2770c44f09653b7e046809105113b76067802902b114c629885ba9db70c8476cc08d003602440158ed7845a0a2276ac28701a203141624e2188163882769c01b005608b2761c093011e3b0a768c0930eda38143b74b85811a023c7688b848c1b183437f4ed1978a06645af4ecf89be1442766c44507fd3b2e01c8ec980e634a43734d3d8b860b3416e8d3d05c93b1e2f183649d8b17e46354b67832e2d9a761c45509ca12d2760c2a30436090a75fc29d1d79088e11082230b753af610982429ca3394419280ac87b7102c1b4839d1a9a0f6a6f1c36b1bc53aee20783690a5a0e7275cc52d07353ade1f583ef1d6b12ec71d4eb3811610343574eb184ba3052757c16502a13ab627884d4815f03f413c80ae9d57075418c81889d53041c753c1cf01c13a961af82c09d47041c750c1d101c13a7e20c84409d3b))) (q (ReplayFast.packedGroup 6 0x13ea7f2c15d17713f8e0f48f149fc319fc3214fdf803e00bc0a04fdd89d60e8423e4d9380d2364a7edc10101053f6602681409faf0b2439f49c3891e270a7eac54f1dd53f4e2bf84cd1f593f4602881b89f9f11542dd4fcd88420faa7e5c1310e753f261d183d29f3f122c7cf4fc7874615127e2c4f3069932e62e18cb91e3d38f62728e3c939f273c41f4fc38906121c245881c939f121424489ce9f830b242e182e2907f20fc411848110613b360468093018a034c7664fbf8bea17927dec0c5019e081c6f442d585aa0b5c01a4fbb811e02340dc4e7f811639fa7dcc207036d3ede0da81b901f6081a7dac55b0b9d3ece1c084449f63112c7bf4faf806a0b547974fad8be217ba47dc44d08ed1fce47d87750fe53eae16787889f5301541c54fa782561d5a7d2c5bd059e16ea303c6070b953e6e1578f9a9f4704c42314fa180ae0e327cfc1310b493e7612f82889dcb120c4bb44679dca119a2d6c2c90b8a16b23d1c7a308a53e6e0ef834c9f330e8c23b4f9785920b6a7cac4831f2704cc2d24f91809e02b27a8c4830b4b16947a847a385921e8a7bac0cb019a3dd27c7cd1905ba0b244ad45578ac2155c4774f8d83c620ea7c5c48d0922207a7c4c1e70fb13596049846d06da35927c3c3211ca53e1614d82729f07041403f4e3382e638ca7c0c031004205027bfc4831c7e173a7bec13105b937ce2de8df29a5b34b42e64f7b826232ea71fc6f70d8238fa7bcc5f50bdd3dde21182a71eeb09cc01983ee9ee7074c08f818a9ea3173437b867f0d823d427b8c10908893dbe3d185ce9edb00d416b86fb88b216ea370c6fb0dc13dae09981310f913da622c81289cb7396c1a64f67804208b27b2c02501ae09ca7b1c2bf0515394e2de8e52888f13fc22385ce995b38cc6568d149ec31b6c34f84ff0b3e0d327afc4370a193d760e580e09eb7120424189d49eb30a6c1624f57854e33741454745804e1d127aac1e703353d4e06580c904e600bc0c44ba38232050a102c1cb04092e7e5c78b9f09ea2e8a7a8c4630b560b72402c483090a20123dcc0f10f71388e2058e229ce703c47394d7181da35c2756c4071d5938760788e1c9e9f077473b4e19839238626ffc1071bfd3d36020809882fb071c0be47898b7e1e2275cc4131d713aa614f8ea89d9f17cc7674bf988161c12381c0610e050bae25e8bf8843b08741754d2f80ae34ba7a5c1d71e393c3601f8f0c8ec713043b1424985560922728c0ff1ca138f625e8e3c9c0f047c7034dcb83a2372a378c1030de11b9e07286e68953075c2544f498bee31aa28ac1d70a2931161518c449e8f0db41f54f458a5a17f25fcc18709612c6e58d8afd04a22fe258dc24b049a2c6a7a1c21304813d0614e82469e7f00bc00e822c8c5b18b4001800f1c210bae17582449e7b084c122437586ea37aa79dc00f07293ce607785fc9e6f16e417e4f358c2201ca748c3551d211e4e21182a70ae2164a2fec7930bf92e0e1088b8296cf139471d4b5f96be2d9c5e24ba78216041c28745538aa6156c50646fb974e1bea64bc10305892cd618d8275192d1b865d38b350dc22cda61cc93f138204cc4494ba798722e9a799c55f13aa157446b455f8abe156c4794f3193aa15444e844a9824e12a2707c0f91c1d34be13a8d2e889f113c257414583ae0512797c5bb1af23cb628e80349e5714dc6654f29823e343a793c11705da0562792c26d05053c8e67d83949e3308043c381fe8e5b1cb42418f189ad314b46b44f21899206ea78fc44b08c130de1068c369e3b12ac0c54f1783823c5a78dc2e11cbd2d7e0cc819316bd3c6638787389e2f03cc6694df18be637c278ac34d09fe1b6c34e4f1383823c460888d089e1f07246844d239a46173a786c19901ce025a785c4c71c913c2603480670a913c063a384449def3424320869309a9182e30584609de7172c65a82dc9c4b03bc12882911c3f1abc6698611000a01c2616c3b11859379e1dd8c2498730ed41d883b71871370e108822e8ccf0a543334cd5849a379a61bc24b1b8530d60b181c103dd30ce26f8e8c8efb1df468c4ba7974e0eec1de8c36974f30cc1df8c34963f1aa467d8c8119fa002c6844b138b6a11ea56dcb1f16252afe2628e4895670f8c2ba4ab1838a33523d1c6f70cfe0b6a3c0c7810b9d1e7e3cf8ac1155e065455f479f8f3e2acc0cb8ada8f3f06640c98ab08d031a0468c4793802a001c70f475980ca018c779474d8c221a8c1ca471f9c4a025a387c7310eb61c3c3a6871f00ce00640128ba7045a1d6477c8bf306be095c6034759849a0944780835f17f51d561808d5a8e1f1d3438f870f0e62035406382070032009477c824d045a3c02387c0d5018e081c032802300321c3c3ac8ba902ba1e7a3a6c71f01ae0354063806700c600640128b0f1ab61d341038af1058a2c741168b0104961d64387474d80c6008c00c87930e1e1d343d081410eaa04c4565479380ce018c5878019004a08b4580824b06a62c72013c3ab004e00643c9479f9dee2e3a38fc71f0f6a1e7c1c087a3090a1cc2783c2b906993016034806508f52fc60338063161a2fc412b8c049e0b092c1268b1c8f271e841c6471f8e3e1e843c9471f8e5a1c7c3d084810e493c0e34f834a9e0301940318bb1160205845eb4eff9586057c5674efd84a205ac5c94efb95a6057c5634ef980ce) (q (ReplayFast.packedGroup 6 0x7ee0b581690b7a16fc0fd8831129627e2418c12b03f107ee85e883083f316f40fd83091526295450f81f918c507ee0fd89051a0e2852386c70d0b7a2112386c70d0b7e1cc44168483113e20ea816cd5520b1227e2ef8d511be23b3c156889f205942f62de848b026204bc43750bb80ae301285cc29905222a3285bc20d216b0a4411e40779aaa01da859c40518be4162858c3f7071d42ae1e990ab215f0fec714471f81d61c7c82c50ad820e0a2a853c5b30bc2034480d83449957170c6554fbb891a27ba602c5bf1b01252e2de84850262255244fc5b103a2073423c48318b7a16fc4a58831025a227a386c12b0bbe17842df8fbb0e1927d62a889f4918f16c460247eba14e42b43f5848b0fcd1fae85685bd214e231c09887eaa15b429c2de855d12b204c442250ab81fe03e41e950a98b7a1552853c5bd0b7e429c2ae89f8a14f16fc47050a58a8e15341d1856a9beb14642bb4c898a3216142bb44a78b7e0c946fa437986f2129c1f7426984d23222851c5850a8915fe2bf85a29b57007c6d5502780aa392280fd01f0069404e2149026981316147d642eb87c60baa5fec429084238525fac5850a8d2c0e22a901295b72fd456d8b0297eb2fd4128824d17f92fd65fa82571811428602d80ef051e357a84fd07904ae185284ec5bf0972179284dc4b70986062a84cc5e3050d425e7248c8f80aa323a849c48319712f0e02a87468e3b170c38e4b5ba1262f0c5ad509581220a9c816509383322d6a5acc19903262d627a2c4131e8942460728074a11f0a9c139508d846e40ea68bcd1718792e0628681090a212d965a08b81032a2e225adcb6503262d6a5e1c19717851556477855511e523be2ae855111dd15562aa8a0ca0f300f483c508b84ba01e2844c03d00e52ee6844816d02c22ee2844d08b15a52ec6844816d1761422e0b18b1ca1132c040b18acea10f09443365085805e04ea841cd890275420619181b69c03075418c8e0098a71084629507f8446326283ec5c70ad541ee29a85baa0f3095c038507786d2102c1cb5075807201ca7a3c4171e8d41c600e9070a0e70b34187507180620e2a7fec03300623ff26d8c0f51b610a8e10d82a3048134960818d24a0df3edc0e681b4845f003c00a822ea0db113423c4dc1875a3702715c3e31c553f361558246896712e45b3437b8b6a12bc259837b1f9941ae21083e8a0d316e423c46d5899e05ec32686d487cf0f9c256506788b211ea653c5f70ba1127e653849ea0cb14b42948c289e730a4479c4cef9c36106423b41ad8396023c0848cee835706b40d54d4180b63502831ccbf0489418629d8de2a0bf00ec089819301da05ec7098072a0bb07247884d57820a018c0ee8d56a0b7024415180e0a0b3102c1b48394a0af044c0df817aa0ab13cc0e18d70a0a7047c7a5505186b20d442f25047a08e1a5a227c4b9089d413e1988304976305845d8504d81de01d227dc4cd09f5412e30b8072a09314643684ca19942066a823c68d208541160998756a0870b2c1874ca5994a0c3a3acc3050eb14106034806508aa139423f503f80ce019481ec5b705f940ee16682e2a073150c4df4f5f89823d7a739c4051ce53c4e0ad8f129eef15c47bb4f25863a3c927a6c0e91e99366e2f88d9a9deb12dc77a47ef897a1fba671c19319c535fe0af8d7e99db0174676435d81fe0d726d2c2951b492c7e02e8b1e9dfb093477e466d8cda185c0388007047938460b08e73076232040a68013000a384281bc0871561396e72d8d18857b0afc15e80e08ecf12fc3b3503589be143a819c1e308c5011e023807ea06304cc68c502f80aa0e22816c1091a2140ae65b90299942346271bc1fd177532ae71b85ca87bb0f742564463889604bc2318cab196d409e1508ea297770cd419980e0973b2e74593815d17753d8e04f8f62a04b012c0404fb9811e02347dc502382aa11ec8078478a043055417e501f9c4a1bea271c4bd09c5384e3268612920b0c8c0fd8e1289c7241425984e303ae038280ec1cb031d3bd626c8e3a9ddf3bbc5748ef51591406e0478091063540662ee81ba9f7303140678fb896f7024c5bd4fcf9c4a3f3a3f7c1850fdd2ea60ea818e96f70db401a4ad795ae2e3c565816116f52b5e80b8ad702ce2ea280bc15b02ba2bc280ac2a504e5404e1bc83e8a0230aa4121500f884a0ea20c0c181095d403601e8e1ca01738942dd5009807601ca7fcc1110382334a5fbcff915f22fdc5f7500783ba11f2802c2ed08f53ffe1d783bd164538961688e249b0701446c14ff9a00a3ffa712c2d3006910fe20d843e8ea3009c3a849bf8556090a40dce25103612444df4e258916120c40e49cf80be38924e1cff91f6d20fe4e7883f138627ca802c25704962c1a801cb291846094460a500188b20b4c2dd4451898e114401a813708d91cf6054873c9fff300c5fb8b169ffb0b646bc462d80c218b27fdc0550281362608d8d88865b0cb46018255162d3fe60e881b4920b12f425647ef88ba12ba3f6c15708fd0cb6129825d160d0cae195832c890f1fbc243848b0fd91fbe48284930fdd3fde23d8ddb08ed3fd62fb84df09863d2428881f91d2110ce21c843301c13cb6263846c8a37146c7964ff38b56127a7f8c67708613fbe3668e989fdb13ac2f744659dc611927f5c3010ba93df61648f7c9fd305cc0da4fe7890a) (ReplayFast.packedGroup 6 0x44360648c62a1eb2d4c8929039968a315c84f500788262d52036c0db00da3d0e879824680db01b40ec8b3882a30b0c5a2406d9e862d4c29c8b550a762d242098aaf00da2abc06480db0482084c59f8257168a0b145578b4704ae0d4c5a2406d96922d5429281bd05c2054432086ad07360e74036800f002633b414b90f49e872abc06d825b167e2d1c1778f429ba740e40ec90069a8f2abc0de8213167e00f46e981cf03b2075459e8b391cea03b46a34dd3967e096c12b8b531ba62d12706cb4f1d2605b40e68b3c98a70b8406480db04820a8c1098b43167e022414b8c531c1a2aba6e9c0c901b614e46e982c51d824432895c2131cd944a6034874101c20a7c88f40778a4e0edc03b839a98a7073c0ee8b3d18a62d42706c01f130d1c1e14b8b55051e2d143838e0ca21f443c2928fcca21f02cc8948b450dde443c59f5129851e449a87ad0f51685449e1518b42a24b040c8725123820e358a890c3c916a5447e2cb8b44a1cb012c4c3509f8b422d32673cc5716990036005800d19cd319e5aa80cb0812104c20a840f169a2d245a88b4b1bea0e8c64884d918cd0bee17d8b388e0f14e45a980cd0192032c0628707155e041488d8f75a2022d32383c543169214e45a980e3007a0edc12d80750c2219cc3838e6316891c1e0858b4d0e0e10142048b490a862d52383c10b169a00f429287071c3a2d22383c107167a038c02d80890a862d5414b87070d5e2ce40e190e49d3b042c5a68405080e43945a44e0d82062abc0838b3d02162d340658e0d16823dd474e82429eeb040c557810b169a041c59e8e0d1682032c84f8b491eea090a84fc107167a040c557810b169a038c7084f7581c6040c557810b169a041c59e8e0d168200cc0b081c1019a28b41d483ab197e2d3c8448b5109ee184436984d49d3b28b42028407169232fc5a84e0d81120a5412687071baf101c2048d87a1ae2d42672c28f213e361c1304cd58392071c0e18b391676383459e45738d4643cc6218c3b1692149429c839b076e2d4a254c3bf01de1844845816d167a168474442f5863212a403481dd084a39f407182a5145a15cc5a281031d3a2abc59f816105ea2d0466a82e11bae2d1a17ac2a31d820bd42a0c5410b7532a65a38ce5167d18a60828b4d02062d141e491188ae70c64254842503ba39f45168629169612ac7ba818f0ae632a2314d11f063212a421281dd1cfa28b45a780e300ba100c0458d5f0c020c64048816309ee18a40f78191068e3aac7a98e5f003a00c428c900aa23f01741c8900f169600c45a78eab02c60644314511d802208f288dc063020603826a7c291052a2d146a78b429cd735e473551198b422d4a88bcb51222b166486b4ccf999e07ba889c599168944460808e89155e43f412b803d21fd443e12d803d1c41349610d82131a4a44361908288a2170d4c5a34d258436084c6928284a2130f1403f4d578822355c5a851078b322d32882c3d10105440e693835f168d44062d08b44a1ff03c403a50fd875a2d3a87dc2f3168d43e6209839aa1ef3d0c59f50f5854643ce1778b46a1e30f140414dc38112370a877cb431cbe2cea876ccf321d7165c5a950e984a6092c1288b53167e2abc2cc8cf31699439e296841319f619ac1cb80151ad103de07b829904a20ec47a24f4787e23d1a6abc40b080a2d2c5a680931aad354e2558c908ed714a43b58d52a1cb11d45a84f299e522d1a3b5c003001a1daa871cfc3168d438612b8b3ea1bf2abc86cc3b5169d3f0e86c8b3d0366047c7e18b3b168a071c5a88e9121bb17b474490db8b322d5286cc1bf1c0e2cea86bc5ed16a93f0e7038b3b037e2cf40838e908d1f1a3c8214d3984fe360a0bccb8b1a7205e27ddc3c31e5520fe192809f0375206e41f881b1f863eea5adc48b092227ba391cb5b0e4532fe2378cbe96e305940b5816d16e1060625e8180a1ab400c51150d3834e433a868c057071d3b2e0728eca946716f41848a32a19f01340a1500380a216fc80150cd8d620f5a858c0550285400e1b690b09aa70a6412a86a6948716f41848a42991707e45224c53882a1c1a602c5bd0612287a5f6c5bd06062a4a5dfc05118092be66698b1f11a7004c1ca484b90962ffc60a824d1651212e4258255049e2be2425cbef04b62c1a3efc32d20051efe3df87df03d2079442547df91a6078c42847bf8fca1f7c0f387be95eb04940c44adb95b62efc5f68af515b62efc5f68af6977f2b6c12c825b049e2c1257ac25315e9128e081808287eb0fd42518c528f77079c65b47418e82354a3d2c5d70f751cce399848b0f492dfe049809119151d0e3a18b7e96c32d845df8197170d2fb612a825d04b62fb2865ccfb20b12d8e0cb8b6281a30344067871106893f560ca81ec9aa73f543de47038e06354c0be50a38a32428a864c3911bd60ffa863c03300620b627b2c28905163d946a54f2584da0c7479290c58512430e07e80aca18313942f750bf8b7e36445414ec394523b0c55350bb876242ea85ec3df0ae942ee85d8a9a9d870ec454d4cff8546429250ac5b30bc200ac048801b011a406c7618710929703c40778a86920b04440a7489f8b8633fc7cb48319aaa0e6a3f5c5bd0acd1c36024822d042a08ac2f0804518ca0a1a0fdc6a30d9107e638687eb03f6122c248816b02d204ac2df883103f21e72418c5bf13dd)))) (q (q (ReplayFast.packedGroup 6 0x2d145a0825108ea2d2486c8f4481e700a4011806d01e603840be8b3d1d1212d45aa9123222505f625a8b550626047c59d81bf04fa12d45aa8029004601b407980e101c605f45a0805f010e02e4298427d84fa2d2425a8b5501e605f45a085250a52152e6f18b5284fb12d45aa827d0052008c03680f301c2038c0be8b41023e2cec04380b90a5a104c2a58b3d037e38bc770454b81c631bc74490fd1e8a2aba25ac029004601b407980e101c605f45a0805f023e2cec0438123024202e40188a2d0bda16ec5a881c7096a2d2c206849d1f86357a13ec02901e605f45a08123024200c45168b3516a609f46c58b4884fb00a4011806d01e60384071817d1682017c08f8b3b010e02e413e8b550a5a43a42098b451d522cf40df85318c621b5c2c1427d8062047c090812301e600a4011806d01c228b40be8b41166a2d4c298856f01c6017c59d8087017216ec2f68b51038e357c365827d169612d62b6865287a30bc45a3427d838e127426b40f38d6a05f45a0811f1676048c6298535169a2d5420c841b082e2d245a884b5169614b424e870501e62abc07780ed168a2cf45a783b504fa271c21a8dfe81e72cec6298b4d082e2d2c20d8b51093a10645aa8c6f167a03cc5a288e707a2152a473cb4118a62d3420c8b490a5a239a382d0e9168a0d8e1b18b468d6b1ad46fe8b468d6b1004066817d1682017c08f8b3b010e02e43188cfd0c66332467d86b50e0a2d54641841f082e2d245a6852d1a7600546b490e9168a442c1624d3b880243f41cb4c83823e2cec0be8b411696100404380b900be18cc35a8c83093a2d442128b49192b0da41eb4c8388020f62382c401084e10a42118b4916a22d2c24e8704966b01b41298255168a446c557465387de0fac25d84ae8adf28b42b78b51081a2d2c75b85ba8adf28b423a8b490ade102c5a5456f8b2614fe2b685ba8a6b008c014806d01c6314c070841d1699134e1d5902521bd0c4e090811f082a104c5a88c95169105f687d817c817728b405d8b550826149404385bb0a6a2d4c1db90e30c0509c601782490ada400205cc0b921e602e4146817d805e090205ec1531906416205dc53f0b7502e6059828d021e00c400e8023005201b45a0829905220a545aa8b451686353c5a680b91d52446c59e8aaf01760c2c16a831906262cec05e8b35167e17b42c9803d049a2d4427a82710246117459c83ef02c22d2c69d8e1302f909c60608a2d1bf22d241d887b8817b2d0414a8b43017600c40148023003a0a645aa802f145a15bc7b640bb96820a445a2806d00520a3405c802301c20a545a1829916aa00bc5168273193215bc15f9001068902e65a0829916aa108c5a5842716920da42148b510046353c5a6829516860a445a280c1017a02ec05c828d021e00bc2c5827104e609d41858319167e2cec106849d02fa193c32980170d2600f42698aaf09ea44ba6a7c29916aa01b420e8d4e9f871b2c26b4eb7884615b475b4dfd85e23f0a2bec391155e0eec278857d168a37f4794c3c316a537f66298dfd211201e459f82551d7e2d026fec40718a627366fe861a8afb107c6f19118874307240e38b391e522cea10fca2d197e2d4410f8b4f0436007c83080cd083e0e842be89cd00fe2aba4e6c4f1077635444e6512d8812104c2078b4d16922d2c04986eca1eb076403950d784a24132756d11921b63a962138d998a6e378a688c40308611bc6213806d0542446c00d87410de22d4a1e8c3d10216020a679c2a11a2131861258253167e33cc5a9429b81da05b4039427d98de2abc085806d145a2d0414d824d168e2cfc752835f04fa366214dcb410a4a2d1c630829b0dc62d0a131c29704c539d65a28c6596a62c7e2cb8b5485eb2c7c1ca424f86d6403c1278b410a8614ec5aa90f516a5093e2128475167211bc807806d145a315c5a68c6518a6093c5a98537165e2d5414c90371cee2cea127cc6518ae2d342128c6f167a01b43a0824f05ea0a34148911b16890bd6807852508ea2ce40e08c531b8640dc5a182f51675319662b8b4d0812435a127c24f04a62cfc6328b4483b30eec5a7406d80da2d340de81cf167a07640ea81dd167239d45a8912d169e342432086931d59314e07880f518a544be6378b3c9c1b19046fec6bf086101b60368c57155d01b60e781d903aa2cf459c8e7500da261e640814c80db261c5a981dd16a238340ea81cf167a03b41e58dfd169244c459d808700da2d0402f81bd0c2e34ec59f912f1abd44c620a840d16aa44c45a5512f80da2d0406d8295052244ba6fec1d51676021c0e78b3d01da07745a881d9167239d4706806d168206f406d84111e1e273c5588c81168a0a5430b8b431a7637f459f513186e63caa897cb43168a37f613a8dfc930f261c0769130930f38345a7806d168209541df80790c2218dc4c3476b84aa0a643b5510d87e211026e9c0f301de314e59e8c6f155d261e0de81d903aa44bc59c406d83b201b459c898716aa44346298dd2a21b44345a9898721ea2d52757c53b0485374e59c806d037a036c5578e0d226203b45a78eaf1902185c03c8071077e0ed401e8b531692321459f4987930e374a899cb391a8f31bc8968b3c930f032400f898722622abc59c81611a8d44c60e78b3ca25f39d468450f5a24a447a036d0f5155e383403650f5a21a43d2896c163169d) (q (ReplayFast.packedGroup 6 0x2cf42f284f507e62d3213ec05f167205f45aa8b450bda2d446e981c50172021c02e82710c661a4c01884d7093612745a5857107dd09c60be8b55000e2d24208824f8bda2d42006cb45049205245a080071692017c59c8023005201b40068401080a355c0708e89155e1bac59e400d968a374c0064249817605f60a48b4100be2ce40e28087000e2d2405c852d082605f41248b450ade09c45574249853e05f60038b4902922d04296810f004600a4036817d0492038c6298dd301c22d345a2841b082e2d1c5a88b4b06a6368c381424980be2ce40a48b41000e2d2420981c50172021c02e86310dae14b42c1417d800e2d242098149168214b402f8b39038a021c05c810f05c233ac0038b4900be2ce40878023005201b40718c5301c22d3420d841716a238645a54149805e0aa405ad0f30481003602f8b39010e071408780b919d5001e0be8aaf001a149400382e100be2ce405c8031004600a4516824f16822d1c05a80b1039207040e2814916a22cf459d842506aa04940938e5f1d522d0c5a2821104a208f466f86110a9601e205ac05f1672001c1278b41168e05f455780b5001a1494170805d017200c400e8023005201b4516827104922d143768353169a0d1462982d504fa09545a985330a6e16ec5aa81271676021c298427d806200a4011801d00be001c05c800d0a4a02d40be8aaf04e20b840368b4704922d141a9834505aa1bb45a68c531b862d0c72f8f688493017c59c8b4702fa2abc00685250172043c6e9825104920d5459e81611b1a19b2124c00d04fa14f405c80b50a4a05f4557800704e20b84018801d004600a4017806d145a092213ec0b91ba602d4006852502fa2abc1288dc3168609c45aa859716a600342998b55000e0b84018801d004600a4017806d145a16645a683c708b23db41a2907f04e63544643843d07e63852138c29f054a2d145a18dd304a2370a127c00d000e0b8401785430a76347473a417d801a0e8c0be805f049e116423c40b580be2ce405a8aaf1a8e02d45578401001a008c014806d04e2038473e82ad18cd09c63148105049e2d342038b5082fb017c89940b580be05f474980b484933db41a2417d8802003400382e1005200bc036817d019609245a9825d04aa2d146a48b40849314ec29b8b4116aa09442048b4506c62d320bec06d04822d0412a825116a62d1429b912d16a902d60be80b5017e0034292805f167202e408780791a1232043368b410a7612d20bec0bf00be2ce40878d3e81e739f45a1400d806200341d480f307822d32079c00d00be2ce40118029029e2d4407981c1167a3aa488a8b4481e700c4006805f02fa2abc7498c5307520eac59c80b9021e34240798e7f190210245a5861716aa092403c8b4104aa08fe7dd8b5282fb00c400683a907922d4c2ca8b550de23ab45a2414f88b2017c266847881e700c400683a90756017c59c80b9021e03cc6848cd31902000c82540f380be3a4a006c05f167202e40878401084a107c20c8b5116962d340e4808b18a6334c59c8d471d262aba003c05f167202e408780070802109420f841916a22d2c5a681c90116314c6754007803a09f40038b4d001a3e0c557400d801a2d146e9803104fa0ea4292805f01722d3c749814f1902185c8438b410a762d4c1df908a801b001c5a6803104fa0ea4011802900da05f408586ed19e6352c6334007806209f41d4852500be2ce405c8c53001a2d445a78379155e09c40a78e9307762d1431f8c8101e6332430b8b4100e6001c11f437998de093c0b18b3c84e32d3c02f80b9029e18fc6408e9319920eec30b82710ca62d02006cc53006209f41d4852508b2017c59c80b9021e28b40e4840719d6021c0068b3b168204942a0427d80be0eac13e8c810c2e0f1455786a7168203cc5a28e9304e3374c845906116a5092602f802f145a10242038b5516a2092413882d31aa60de409440f3805e01b40be829d01e51a9e1e28aaf04fa320430b863f19920eac05c86530d4e2d1405a817c8d4f0eac05c82f304aa3ca2179c2f300e9194e12890d705e7001c11d427d80be2ce413e81c1167a31bc557814f80be2ce40878e93029d09f602f8b39021e054a0bec29f00be2ce405c810f0062008c014806d145a0384376911b01c6041c5a68aaf167a05840e0814b19da320404380030c2e2cec0398125024e0eac1de8b2f16a503ce8968b550a86090a02fc0f300be02ee1568b5480bf03cc02f829f1689017e0918121005e28b402f8b4101762d242a08155048902ee02f8b411ba605f4557802f0242048c13e8b47023e2cec0908123017200bc17980bb048909f6516825d16a62d1c179907b048905f607980cb1ba9017e8748dd302fa03cc06f811f1676021c018827d16a2105402f8aaf0ade2d2432985250a5244841d446538ade2d246e980cb186e2cfc2cb91211ac115be6e9852d186e2cfc2cc90ed1699017e0be805f023e2cec04380b919fa33ec3188cc90ade2d242968ed71ad115be0be811f1676021c05c80f301be048c0908031145a0c4c2a5c3ab165e12d65a983bf169d0c4e353876b0a4a152a13ec3131ba6007413e8aaf0b2e16645a98c6d169909f60be805f023e2cec04380b919fa11d45a490d921cd05f607980df0196047c59d80b9004600a405881c7037e2d4459e8c7718de3aa41548b55155e) (ReplayFast.packedGroup 6 0x524153852b1686199c3388cdf0d5a18441cc800921ad053e07b8b4d0726107c0168b41052200ac55782511ba6053c292821f16aa05242a7874102a210445a88c7716263c2210fc41f005a2d041488dd3043d053e20f802d16820a446e9814f16aa087e209822e829f03dc5a6841f005a2d04148802b155e09446e981490a560edc5958b4b0f262d0c3338cdf0c223a4c03c40f78726107c0168b41052200ac55782511ba601b407b82c3076210145aa821f1686024415380e100ca2ce417d8709029d087e0168b4100562abc20f825101ee2d541c982c3055a087c17d8b391bbe023c59d81c7049d0bee0e4824e843f00b45a08089080a00ac55783b1083e0a441288dd3029f016c6d4402d883e00b41558b55220e00b420f814f05562d542cb83cb16a5087601e825700ea18443398e62829f00b41558b55083e43ac516814f169214ec6f5837706de08745a3414f805a0aac5aa80df083e00ac557821f22562cfc269814e843f00ac1d08aae805b019c20f802b155e01b410f8b4d19e22d2c0168b4905f60e8612b8ca8805b087c5a6806700da1064070802d0e822d4c29d83c71bd50bee10f8b4d00ce107c0158aaf00da0bec5a8841b01c21d040a48b5507420eac0a78b3f1d7a2dfc3af43a180562abc86c875285f700ac55790d90816022c10f8b4d00ce107c6e9802b155e0e840a48b5505260bec3018d410a4a00f475e8b3e8743107c0158aaf00da1d04070841d16aa149c14983a11655087e20f82af043e44045a9421f883e087c29c90da843f087c5a4841f055e01b4889824307b61e2a10fc21f0a7601b4213878a883f107c5a244b58796443220fd10b1b8d0fce15186ef05110fbe1d890fe875f00f41cbd02d00e90d161508d9282a30edc2fe402b82a2149425a834500562d121a2cce705ea44620a8c2f516a6107c1f98b4905ea2d4c0a88b410a5640e4015c3f316920d145aa82f516a61d046378b3d00c601b401582a107de2d340708b4b18a610141d7842906d22d441cb84f518bd135e35d843082a30d145aa82f516a61d04031806d055626fc25a80e1083a2d3469285a102a112d617a8b53083f040c0828f7487e70bd45a9834516aa1bc45a283f3020a427a1f9c34516aa109c17a8b530e82018c036829c868b0d1467342f3841e098a007c4050382058c1d682f3001e2be2179c163075a0bca1f7c4230542446a17ac04b19ed0bce0e082f485872d245a0829100c2314c200859916aa108c2148b4b16a2022c1b490fd19b6001c03681c303922cf459c8c6f155e416435586ad1992186c16182f287b72d542118b4b08522d4487e836901160184629840104362d0c1478cdb05f733540e482fa843f087c75743c9945a32fc808439da1e63d021bccddb16a10d8e01e80e3053601d459e8257020e2d121a7c2510522374c003806d1a1619ac03c86531d260b0e170815884e30ed45a484191bc5053e01e82931ba63d1403a8b410c22019c339806d0526398c7a28b4320b62d020a4c271020a2abc0a48b4516a610745a3814f069e2d041288b3d05862d3c0b683cb0fc10b0e1618b4e869f032c29c8f4284e32d3c5a98149168a09c48828aaf083a0b0c1e5841d00da1d4c3a8829d855a0382138c41d00da09c45a0825118c22aba0a7c41d00da31bc0848aaf029e09445a08271855614e43c5414f969e04246e9841d04e20d3c5a186110ce60a745a082ab029d0d3e6378aaf021210740038a2d058601e403a8e93006e06cc17683cb1e0236e2161c3b51b322d2214ec06d055a0d546d2427198de2abc084841d00da024415390951ac601a40138b491d2601e46aa9059169615c47a3414f80da019c29c905b1d7a2d0c7318b3e82930a840858b53083a28b46f282c3190e0f2c22084c1088902d614e80b4824f063c59d40d9876e398205dc1c31d6502e61e38b530e8201b4376911e80bf17b45a88b3d155e05845a784f30fc900ae0858cf2801b001c015801b005a024c3a08b4b16a6102c5a48537078e0362003ca2d0062001c5a4800d16760494093805f0802104c208840b16aa2d445a584ab0a7e0fba02fc05f16aa053c127405f829e2d4405d8271001a2cec0038b4900be2ce400e802301722d146b38b4d02922cf47088c93155d052605d80b922062d1205cc007169205245a0852d029e2d4405d827100be2ce405c8023005243a40be81c1167a31bc70d8aaf01ee2d3205dc1491682001c5a480bb055a2d54296829f054a2d145a190e90b32199c5a686710d5a3aec73c40bb8176003459d814f16a212ac5a5849b02922d040038b490a5a0f6a1a2d125222509f62558c5484e3008c014806d01c6314c070841b169909262b8908e845f14b4874817d9c5e08bc1ce400d801a05f45aa805f1672021c0038b490172008c014806d054214d412480e12236041c0858aaf167a2d340b08405156109260be8b5500be2ce40e28087000e2d2402e80b90802108c20e863316962d343568248801b05f45aa805f1672071404380071692017405c8b451ba609c431986ad001a108c20e8b4b169a09261b490fd072900365a28dd300be2ce40e280b9010e017413886330d2618ac33a800d168e0b84124817d16aa17b45a8827d168605245a0821100be2ce40be8b55038a02e4018806d145a17a426b84d5093612745a583e904c20c2c1a28355069e))) (q (q (ReplayFast.packedGroup 6 0x2cfc0a58b4d1d12042c59e8b4502c2333483c414b824e2d24203840916a22d542a183c8805b00340658127169232145a98213048600b45a28543163d049e20984111b0d03de109800d019600ac5578243005a2d1412e8b53190a14e48038b48805b0034065806d021644b45a68b55080a150c5a4400b805a2d0400580b7a1e6005459c800d01c6032c0158aaf048e330c59f825704b62d145a9810b020e14ec5a68b3d1c222d22005c02d1682005459c802b155e002c0b08b47167a0bbc6cb400b802a2ce405b8127016e005459c81c916a200b45a0800b029e2d1486e800c8177083c67240b7805a2d04005801516720034071802b155e016c6638005007a33b459f82e101ed002e00a8b39001a038c065802b155e001c0368a2d0112022c04380b70006002c5a18b4b167601c410d83191d56184472e818f0c6e12940a5883f20a236d2016c01500562abc74980bb001a038c0a88b45005a0d1c30a80bb001a038c0158aaf00e20764001817c805b05445a280bb02ee05f400680151672070459e802d1d11076600680151672070459e8e8901c600ac55781d900f105f60a88b45002a2ce401589cf155d05de00a8b39001a038c0158aaf0112021c05b8b4316763c6c33741518176005459c800d01c600ac5578107167a07043378b4705c20d4c0a78089010e43ba0a7c015167200340838b3d0382038c0158aaf00b6387a05dc01516720034071802b155e016c128824d168a2cfc0858107169a2cf40b081c101761abc308814f000a334a0a7c00d01c600ac87a8aae81ef084c00680cb048102ee0448d2f16850056006802b155e00540838b3d017605b45a740f384ea0b0205dc3d1017603dc5a040bb801a00540838b3d029e2d2423a8b510386042c5a68407169e13dc0158aaf07762e9c07980e300b602ec0bb83a311aa257c3cc815082ef23b44bc87b702a308cc35740bb801a00540838b3d02162d340a78b49169e13dc23a8ba716a203cc071802b155e016c292857d169602ec11a82391191053e07986a3001a00540838b3d02162d34071802b155e001c1d884051d7241641cd8b55169614943c98b43052a18b40e1837881ef03cc351800d002a042c5a680cb00562abc516839d0a4a311c2398b491d3a350a079cb4f001a00ac557801501e62d04308810b169a031c0628007145a0eec1b18b3f0dde084c17c8e6a81e71b24308800d002a041c59e810b169a038c0158aaf01e609541268b53167e2d1c5a783bb02da13dc14d8495006e117c6978b431b220a545a484051bfa18b2079c00d002a041c59e810b169a038c0158aaf169e0eec0b68078802b00340158aaf168a03dc5a08251002a2d242398b4f01e618442548b53029e3ab45a6414f801a038c06380c500562abc0038a2d02122cf40b6807920f201c41388b3f006e0e9434a40f3969e00ac557814f077603cc5a6414f802a2d2423a8b51169e00ac5578b4501ee2d0400680e3069e1aec0798b4d080e13c421840f38da600545a4847516a22d3c5a280f716820a440158aaf001a038c02d8109167a070c27980bb1696135426884150782126c5aa83910b0a324200acb4501ee2d04148802b155e094407986110d46337c269814f02a208f400a8398829f03cc30886a309a62d1407b8b41052200ac557800d04a2337c0038b4d021a10141ca801504760b840d940f3800e01b40ac802b155e2d1407b8b41001a031c0628007145a0b840798b5108e22d3c1da8363167e08bc63d8e6a81e70a440158aaf04a2003420880f303862cf474490fd07de194c0048ded0ce103ce00680e300562abc02d817d02a22d341d880f281ef001c03690fb02b103ce6d4800307dd00360a780f3169a107c0068b39005b072488b400d81e62d3400680f7169200b45a0841f1ba600ac5578475169e2d441dd84f1069e135a0a7c14f168602440798b4d01ee2d24034841f00da05dc07082a721b505de20f80f7169203cc5a6842721b5053e0798b4d001a03dc5a4841f005a2d04148802b155e09446e9805b0112370c67e852506d6053c66590da829f00ac557841f005a2d041d5834e81e703cc07b8b4900d2106403681490e820a72079c0f7169203cc2928c58824f070459e40f3829e2d2c07b8b49083201b403480f31cfa2d0c0168b410422003420f829100562abc12880070cce19a433a86b104c20c2c1ec849b02ee049a079c0f7169210640068069083e00b45a0829100562abc1288dd300da0b0c6e180f28587107c0168b410522374c0a78b4b011600ac557800d16aa03dc5a4841904a20c4c1618b530a4a09c45a742c396aa165c20f414f829e2d52117c00700da05641768b46829f03dc5a4841900da44a425a8b52801b03dc5a4814f169a003462c414f829e2d4407b8b4900d210242018b551696024c63b400d80da03dc5a48069001a2d542078b4b19e2100473e8c66801b053c5a880f7169201a40068c76829f03dc5a4806900da101c20a840d169a2d545a582ad19e103de07b80bf029d03de0168b4101ee2d340a8841f052200ac55782511ba643642fe421f882e12d20a8c52d043d053e0a78065045e102c0a88b4a845f03dc5a6841f005a2d04148802b155e09446e9817d045e087e295814916a9054607b8b4d00562abc0368cf121b203dc5a6841f005a2d04148802b155e09446e98f4516aa) (ReplayFast.packedGroup 6 0x5d4225849f20e51c0e09989908de3015c6c846ef810e127420680c2817702ec41481330ffd1bb65c081ff0a211bae2998de2802b37c400a8ece8daf05c403788e88d9f0d2c34b86990cfe1be472046a79dce1c9a34acd1903c632822b6c325063a15b434a4653857210bc1f2456d88aa178c2f085dd09ca43045b38653068212b42118e090ada1a9c23f4695863a0c842f185dd09ca1a545b34399a0520e62365c1330f911ad60f481e311011aae355887d02621f1a355c133025a2042336c45509ca19b2353c53d0b251a560ea8d9c8cdf425c23d441f883e26c445481e3107919b671d8e0908f1194e22a8b670b76075457a463f912624fc4ea8f95139518f6493898f132e220c7ca899c8c6741cc1868d950c7a199a318c4eb1d1513560df84d4802b042400a4277837e09da007c0f5001d18b604490a08c5303bc845461583a23772301c3231ec517f61288eb0896b0ef425a437982160de2067c0cf214d164628c8bf48afb039483a4573807242422b7c15f20b9154e0c990568a271304289454b8bee3d7a121c5f3048506d60d381b483af067c0eb453f81fe42ba29ac1111afd093e076824e89c71154271453181de388a296c15f202d144e2fd85128a3b08ac11682152131145607d8e2889cf0f046d644e180a61a5226ac0e71fa9134e0328091042a045c0298035054a3264718831500bd134620b910c896b00f412d90fe8953075473e4439827204dc28d42478552091a20fc41f03ca07a4446441f9f1220621f2c1e71e290f6e2628e3883b7076c2e943d989920c8c72943d1842a423a1e4c51508f50f1e0f48fe6874313046ba439f82563fa200ac41d00290e765c084410a190e66099819a86f31074222437789d2162c7bc418189c60f9407084e7030109ce28c851d04e50dc6083820686c711ec08b8ff6869f2f6c5da8161160d076e2268e4900aa0e2c1b8836b08ee11ec0ed8f270f110c4e48684850fe10bee27284551c890b0e2028e10854f07040f6429d82d236c213bc16720bd09c668a82df025a04c443e424f82ce338a121c4e10483163c2f7423f88f211dc0aa839e84771a343678ff3061d08e602a8f81071908d60658dd083f71044279839503f61252119c41707d108be82a8d0d053508a620c847c83b304640c541d78232072c0c541b581f602b602680ac82fb3f8468c41778aa63cc20a8c15102ee2b9c1268bd882ef095c1258ae482a32f4c571825117a1053e136831d051105260f1812d1cb503de0a488e3029203dc2e1896d066226ac19d89930b8227f42d382b9069227fc34b8df50d1a097c186414981ee3542093c325036903de07b8127029227fa0a5c2850516178c18e8f7707fd05260a484c113b905262f9858f0b22170c3d987b112e6137c1a18b8101c1049e07b85c1141103de2e085c30b0a16342c587af12e227f43d684df0be60d0c07080f713b6130428640f78b8210e44ed40f38062008409d40c1825e04c443540bb817622640968944817704bc09888688173024c2108ea0816f075c0c740b5973a02d45bc816b15a902d60b2815f159101b628c856480bf147c1b7402d84da15ea015c3e30af500561568ea6801b176c80c400b81ea3782003c00705c202e45a080151672002c006802b0dde2cfc38391268057001c17080b9168200ac557805f001600345a2810d05260a3c0168b5516862d240a48c3b221e153c5a58e591e8d001e05c8b41002a2ce40158aaf00be2cf40b0800b001a038c003806d016a2d140868293051e00b45aa8b431692052410d83b7211602ec3088ce1167502d605c8b410016005459c800d016e2d0c3838b3f042602d205bc0b9168202dc00a8b3900562abc02f8b3d02c20034071800700da086c05d8b3b1aba00dc01e8b3f04ea08a205dc3191d5639740c784bd107d02e65a38015167200ac557805f167a058400680e301722cfc01e800b05222d141a98295168602dc003806d058209dc18082e11aba2cec18c8eab1b42063a05cc00b05222d141a9829501e62d0a05bc00b00562abc05b8b4105220a541268b4516862cfc5a3835301e502de00580c1016d017e005800d020e2d141478b4305262d541488b41018200ac557805f0ae6184202fc00d020e2d140168b4900160a445a09111195100b6005828f16860a4c5aa8291168243cc621400b801a002c02f802d1bae3a2202fc14b168a00ac557825101ee2d02016c00b0056052c006810d029e2d2c59e81271692005459c80cb155e00b45a080bb0c2218dc66f8151087602e402f8b5482a30e44292911d0299053e207840d1b0d02ee59e802d1682005459c802b155e05840a5800d021a2d1400581271692038c038800518b214944c39086805b00b400680cb21ee005459c802b155e05840a58b45005a003407180cb00da41e43088673029e02ec5a1414f82962d14016800b024e2d2461d8c430a76319207bc14b168a002c0158aaf01ee43820a5c00b001a032c036810b225a2d345aa8407049d00b60058127169202fc00a8b39001a038c06680cb018a00ac55782e1005a2d040a5840908062d545a58373029e041c59e81610cde2cd411f414f80160b840168b41017e005459c800d01c600ac5578b4504a23a4c337414b802a2ce4006802b155e2d34744810b167a1bac5a2402d85c202fc00a8b39001a038c0158aaf005a)) (q (ReplayFast.packedGroup 6 0xc8449c86ed12aa079c11d8e6e89f316144ab44a1864206740be84f912060f1c2b689af02ea17748218691137216142f78e15099a0f5425044f982fa067418e899d09f21bb40ce856d02fa16741e3460ba0521eea2bfc57f1401167668c867d1a02410c0ba86c3140113e6376819d064a15b40be83c7063a178c0958133074e079c3d687030ea21eda1d3ce4913e505f61e386ed0642178c0be83a709f2182c2ce812b026639244f785e306420f1c0be83a709f22124305459d82ea1672305c1750d1e04ac09987928b3b15fc8148f548aff346434186591f1a32da27cc3c70dda0c7419085dd09f226144cb8cbd03ce26242bf88d08ac3425c23c44f9863a0c844c286ed063a265c2ee83c7197a0c9418e85e303ce2344783869d0db626244cd8481085e14644c784fd0f12425c2669068874f0c74493817d078e05d42ee8cbd0dda15b4192831d0642178c2f08561127a24bc0f384f91232214410187fb0b3a12142e8893b089a39241d3866e8b3b05d45e24561864224dc376895306420c74192856d0dda0f1c0be856112a6123c40145618ca605d446181e710a2080c5e244f98d1641ca0bec56d064226b41e386ed0ada0c744a784f913f6078c096856102fa233c68c867f0fc915862ee8cbd138905f6247806f02e205f44ca44f98ada20d21e3c56d064a228c3768325114e1774192819d078e32f445643c786420c940ce888b078e22543ed832503d2123c2bf8856878f0c943a285dd0642067444585610c160f1c27c88910f9e123c42688910b3a1f3a27cc5dd064a178c2f0844d1c9219bc2e880f300aa14cc3d2900a878f18cc1e387b10db90f1e319845f078e13e426686c10e4e30246904633890a12043e544f9878e13343f28c090fb10f1e1e384f9085e1f2a305c86f197a218c3e18847091e16760f4857f857210bc78a4561864a1bb44538325033a22b42ee8321064a222c65e85d10a9e214c192831d110621d41928893057210bc68b834904be1a6c4558df50c1215fa1d3c0550e0e0e9c37544fb8b863bca11fc36b0c620ea20cec23f0c8a0674165860b0ada346433e8d010ac213ec2ce8ef301ee05d4187459d8ab608fa27dcd190d0a1bfc27d45618c8a182c0ce8d190d0a1bfc11f86ed064a16742b085cf09261f4a2cec6450c16067468c86850dfe08fc27dc48d1f6908fe322819d0c160c942f1859d0c7a346434186db0c661ad4361873b1c921e841c08383089a21c43a5813b0f9a00bc24881e909f608fa39dcd190cfe1a5c65987ca8d87346433f8697195d1ad6322860b033a18f468c86830cb216742b683250d861eec35a46c38c1619142ce83251ea2226a319cd190d0a1bfc31984528d6b3d4468c867f0d2e32bc44c463d8b3a191430583211ea2267c4d383810642268a2cec645033a0b2c30586ed0ada0c944538d0313f5067618e86ed132e0c742ce83250dda171c31e419b901605be0f2817102de066c0ce84ff01e200f46be8b8a8b3b0c8418e8985063a0c9437686450c16167435a848d10f20e0443d46b58d9e1ad43e346ab870227922cec6450c16079c355859d069a34b434b85a71dd916762ce81e70b9e1bf436d87b28d570c74248848d101a0e0440746458f5e1bb42b683210c160c7432287f70ffe20043fc817503ce1ff47aa464586421bb4192831d0f52247435a86450d320d2a322c31d0dda1ea44928491064a0c8448e86b50ada248c30586f90c8a1b0c2e6816f0e761aac2e0814712421d2449447a98f5e1bb42b683210c161ea449a894d03c632dc3fec6590d3a0d2a3d4c7af0c1612440f286570ada0c8449987a90f5e1b962cd859d07c9195e0f28491196e195c32d86f90dca173c2cd84fe8f5f1bb4192886b0f5e1234241886310ce0e0443247af864a1bb4435832110c2171c10187c303d21eba305c805064a1bb430587ad01820c8449887fd03d2124442f4805864a1bb430587ad0182171c190880510fa1fe43e181e71caa1ea243ec60b0b8e0c9437687ad01822014190812f10c207a442fc85f0f5103064a380c11001217e3058e5490a307540c647e19c4a00d429087888c17182c19283211ed61f843d6c12b0f591f8619089a70c1715b4376812b0c16178c72487e1026627bc4f5884983ce05d43db45598b8215642e5482983ce3c1a3f0c3250bc604ac724889b0fc21bb419288a68fcb1a5c65947e1864a214c098856d064a1f442ae8fb08ac3158442847b7a08e0d2a3d9c59f09fd1ec63608f1e8f5f0c245ef47ad8bc63922305c12b0bc6392430546ab863a0c94376892510be247c0f3842f088f156c223460b8d56178c190831d064a1e642b686ed0c16249442f89231242079c22584611e061b1a305c31d064a1aac2b687ad026621fc22588490aba182c2e747ad863a0c942f183210f321aac18e832510fa1bb44c681e7119a15746918f068d570c74192812b0bc6392437687ad0d5624823d6c483110204cc4924799825621dc48e81331c9226023c9ce49134d1e2e14a8e7a8c67170c1668d3d05ba3bcc33e86850cfe1a1c68086ff0d2e3f0468d834b02c615443194703925a1c0c442476b96e205a43afc16315791d4e04682848ea305d44f6813312a11bb619285dd0bc60c8426f850d0dda1442384c13f178604ea376cdcb039e1bb2383d00102751c168078b12873305d40998398893f) (ReplayFast.packedGroup 6 0x412206bc4db1cd103562c285ee818f12ec1f18e450962312c22e8188817b40740dd40b58ad23baa034c2ef0545019e0838f58803330cc3878018804b0b240958ef2803300640338304803302d461980190f6a1e8438987250e72120c7c9870b09921c8200cc7a10031008e1258a1880333a3403384cd00d230cc012904101aa031c10080190e161c9438d8717093e1ca200cc023003204f43ac4025865e0092034c0250bea0c8c46385e480cf0cc40124065972a2b1c1268b9280c712fc6ba40259da20092013cfe517350096012875b00c6009c58086cb1dd22c72013c0270eb60944774872c804f0094398875b01ae019c77c8bf31a4e1b2c60340258e621d6c06b80251da2349c013872d04a2095c5d6402781ae00943ad8ed11a4e019c0328063004e2b4c02ccad104962b3a013c0d7004a1d6c06a8ed10dba349c06381ff034e067c0c887070e621ad4034806700c601640138b0516122b7c55b8bad056e0ac404381c5012a187435784050dda141c5f8402781ae00943ad80d51da21b7469380c703fe067c0c8854d00c61cec1258ae1004e0b847484027822a0714031806916321d6c013815302f202f431c864106162c6c33a864d0d5a05ec75c849b16423ddc3c58b148e77035c012875b1da2349c35a806305722bda36ec7310eb6035c03280631de21cec69386dd04963bfa39dc16b02ca09345b9473582d605945bb46dd80ca018c77d40258e62019403180250e6a389c3b586dc8e6b3ba4398875b00ce01940318151177205b40b18bb104962b42396c7310eb6019c396816517f60934603472d80ce01945d7824d17651c1e2a6870f06111c1620283948e07126c0bd46ed80d2019c0318b1108222c2236ec06500c62dc4566815f15811b2e033806304ae092c58744fb859213ea363c32501520a2a361c0b100e5153605a854d0f421c922a6c0b51ab630cc3da806900ce1ce439686c30d8e170c2e087170e6a40fc2f6854c8d8f173437b86c120823c7c39446c380d20194361847f0e2e11548498728816b0194031802300321e840a080b48d8701a403380651e6e11fa35ac74f0d6a1e442ae90410f1e3a3426f87b50f423ec43c646b598661c3a353c257161d1a5602a8fd08b67391c2d985b70bca18362f486d08ab3423430685588d1f1a3c3a14691811e3d72347cb610332064c5ab450d8bb2177c286468b871a2afc1c54677810a022c5ae436f88f62c4c2dc836e8cdf100c218867701310dbe1b7901e8cb706447a5445b88ba116c01a4659807e376232ac51703a21432329c5f70a1919261fe8e288c8b00b421186d08c7b013c11646338aa6384c189460b8a4209ac2bb45dd82ca2f722d1c31d04da0a1a2cec0871aed15fe0ea831715e915b61d88f388ac3032406e844489f316fc6e444638e0a31ca230c04b071d0f1e22a8478874f06c40dd84bd17510c4e01d80ed02ce01c2138c089051e33f20cec10b0889066e189890a82fb2fe46a6905882df05cc3db40c182de0c940ce88ad0dda06742b6816f0336030418e817d1332178c138857f02560e9a138c2df140105f60ce816f063a26740b7819b033a15b4060817d11d220e40a4c2b9029105f60608849033505be0cd80c102fa1bb4192831d0642178c2ee83c708c2118c27c816f04e22044060819b08c2118c42484f884e3079c1cc881302df079c09684fd040604fc5c6830105c2263c7e584850d8e1b04324865b0d0a1b740b7827089fb04b430544f9864a03040cd85dd0bc605f41e384610dda0c84101813f0faa07a444d848502622e3a231c19b08c215b437683250bba178c0be83c701820c8427c8899040604fc3e881e90262118a27cc5dd0bc60c940be83c70ada27ac230819b0ada1bb4192817d01820c8409981e70bba178c1e38203027e118e5c78485106911862b686ed064a17742f1831d02fa0f1c0cd80c108c2264c47188a113d240c433f86971066078c78344618bba178c1e38997114e05d416f8461025a20aa230c6951055066e060817d033a1bb42b68325063a0c842f185dd0336260c4d5888913660f1c4d282dfa06204cc2258464833715b419089ad064206744db85dd0bc60c8418e8325033a05f40cd82df0dda15b406083c7130205d440a812d03ca080c09f885116f90b7e44783c7110d066e190832501820c740cd8985111605d41cc903109e63fbc33e419b86420c9406085e3063a066c7b586a683371e6439386c70d82192436e880b1fae1184363865b0d0a3dac68c82df033621da230cfcb0d961c9a11dcee30e4d03060be86ed0ada0c9418e83210bc6177411d83c7018224c44998861126a24743fc823f83ca1182060c5dd0bc60c74192817d04760f1c376856d0642030411f43c7878e1742060c0c11186230445d88bf0fba1efc230c48508c503062f182b9124e030423044a18b463f4c27e40c18572078c1a686970caa03021e3c44d1c9219bc1e380f30786403a060c1e30182253c3ce87ba818325340608cb688c31fdc40087ff03ce0d3434b86550f7604ac724879c847f08ec2ee85d1064a211c19286ed10d61f0c0f482b9069a1a5c36083250f861bb42b6886910d605f42f185dd08c2219c226866f078608fa230c44b090a11821e3c44d0ac108ee0ce895882fb1774250817d099a13e42f7417d833a05f418e84a1125a0f1c2b6895102ea))))) (q (q (q (ReplayFast.packedGroup 6 0x37c4178483107a1cdc1f384c1104d037e2e18589004a172c37b867f00c6107c06f8746883f20f424688210702209a06fcfa712ad009603185890916009406f89a9113a078c65540df804a018c24887670b8616242e586f70cfe037c454402580c6124424580250f4e1e344f840258b86162422684c708da00944ab406392fa018c40c87e90b12170c2e486f50d0e1bdc33f85890c0e255a031c74500c616242e185c90dee19fc32c40638e8a1ed406085890b86172437f869f0dee19fc4ab87750eae215469085bf1e0e018c20f47b58e8a16242e185c90dee19fc06f888c8e8b1d144da85890b86172437a86870dee19fc4ab85890c0e22e23a2c9570b12170c2e486f70cfe26d437f869f0e8a2792303c5c31f2e181c1258fc08e870a247c2828a89db13b43a146598f6a255a06fc77512ad034e06f80d281a30cbc06845c181d619622acc5c10ab11eee1d587ba8f6f03d43db42c381da0b0a08ec4690239185608486148cef021c33b471380b6331a03bc41300ed034e06987128dab071c36a418188aa0602005c1c300151eee1de90ba8f6f10146e047b58fe6216a3c9c055071d16ce1d1844d1fed0e9601883a50f250cf619f833d0b651ece2758716858f09fc16347b189f227923d7c4df06aa143a21dc43508761c5a3d6c1e509fd1ea671a8d508f43355483b479b8b8617044bd479996ca2d645b18bc088ff2d6c23f479388ae3fda3c8c53f05151e1e2df84bf0f0d0ede7ff8b25076e30923c7c0ff1f211e3626183e68f17137c28987168f07162c1f4477f809e014c0dd477389ca12e43bf476b89ca382a22dc45b0959047608e8ffa8eb7408c09d4759993a362223fc83b090620b21a0c44d08fd0ce61a080e0866f0cdc19c80e085f316e417c847e8ea3030414446d1a04e1b423a7c12d03c62e3231ec2830c7a0a1a1d3c01d014a0e9a28bc1dd01c10c36186851701c11d2e21482a101c10dbe0aa836e8dcb1b942c4472d822e0bf2372c5c71e66153c47786cb8746428a2c4c55d11e1161e22b86ca87b7089c7ce41b7815213240db40cf8b0e16240704015802a033c2df89bb120e13146434015933e005406785f107b61cb43a74015802a1b944ea8f8b13951b9600a872d11261d2c37289ca87b716fc4dd83db120d1d3e4c4899f1126207c49f814911ad1d2e4ea899f1126272c2e781e70dfa3d8437f4749819a03740ff472d819e16fc263872d0bea326a3a1c4eb01c1034619880d10e2d1cee19184c70b7e3efa120c4eb048102f605e81b886cb413c1b2472d819e1cb43a1831f0b7e005448a8fbd0e76113455f8385026e0dfc0a982d50b751cee48a80cf098e16fc724873b026e04e41678d790e511a463d185c3044e1a4469647438e5a0cec3968015019e0c7c7de87430152131c2df8e49089a04dc09c836306d61b7486447459f2e1d5c113812b0e611d0e067873b898e113472481391b0a0d8a0edc4c703b51ce67fe838a8e5b1cb42f880cf094e241a396cf33002a272c4ea8f8b0e591cc672b8f9b0d8d1cb64c489d5133e272c40f893f0b9e07a416586ff1ede1a7c113834d1376241c348c2af0d8d0c3e192830e847f381c83740cf847e0cbc067451783fa145a00cc0190d210dbe00c836e88b7006422d472980321f82270c01909c110e600c8438830300640c044a9803212a205cc0190171146e00c851a8e4b00646784721803239aa38dc01920151c6600c9094857b006415e471780322eea38ac0191c6d06b600c81ac8e270064677470f8032404a271c01909c51c2e00c8b7a8e0f00647e7432b80320caa228c01908a110ce00c84328ddb006471242d580320b5236ec0191f5d1b4600c8d648d97006479746b580321dca340c0191a95190600c8ea28c7f006473e45b380323a5a2b4c0191d51153600c8e2c83e700640f944db8032386a25bc01918ed127e00c8dc4884700646ac40e180320382186c019188100d600c8034819f27044cf881f061a30e421189cb019e17c42de823f090a241c4dd87e51c721b0425d87271389114e26083e68847108c06743e780320f9a211c5f10b7a08fc4838e39098226ea186c0cf0b7a08fc2f88bcf1375033e067863f002b26ec6a8801909820052067c0cf099226ea067c0cf047e38f44ea830d139627142258452873b054c36840cf803208fc19f833d0be6137c19d8d51073a2f3c06784330f06108c2c5873d12290e766a884df0be637c420e839c802b1e6c00a44539c7e114c19d89608733078c096868086930d2412f82af0edd08fe4dd823f05f6274a186cf5b139508fe4e0890707320c342f885bd13760c8462783a11312271444989cb047e207a1ccc9c1061a26ec4c48907138a16f42f88c4f133e24fc449881f03c60e62186c9c1061a27144ea849f0662258224fc93f0b863dec40f430d93820c344e9430f81520a22186c9bb138a26244ea899f061e27442c2849f120e3ccc49f82cb061a173a187c9d50aa227542e089071312271449f82cb0b960c3637b86ff0d1a1a7c187830d069205d412f82af0ede224a24fcf5b1aa2272a1f3c0151aa10f1e18e85b285d70bac18c8e2a85d70f8c2f685788057391417585b509760f8c0158e0109610dee00c845b07ce00d206bc4b701ad0ade0a985ba82f312e438a837b02a700646b640d780321c6400a80d6827b13941e341158b0a) (q (ReplayFast.packedGroup 6 0x21243e54415820a2c1c0848bdb182205b40858c030526016c07f8b69010a038c0648c1309e610540e18cd7018606440ca849b0ff62f3239ecbdb160e0d3c0b38cd1172d164652485e481a303446438edb03ee07c42d787f71565136e05c84db0e790c460dc825f1c6506de68c867d1a020b2c192830f0d8e097c15783111cb605cc0ef81b688bb0bec5b784e50fd106160c2845d1c550f46192828b050602942c843c78d8e0f443b74235909a22fc09687e282531d2411a80191ac604a20c3c4bd030e0f1a1a4c5db064a027c856883e82df05bc0958d190cfa19fc6808697069236da0b7c4c901520c9472b81b903be05ba2ebc0ed19ad033e2eb80ce88af17dc287850d1dd6356c22b886305e211f2431c5f70a1a143c775845708ee11f422c81b288af3cac635803108ae11e40e68def02b121863bd878c8a2f106c28b485f803e4212044c0891b990ec642f83b115de0eb457843b187620ed45f3485f97c62bac1dd8be490bb127436a47538ea623da3f2c131090a1f942d5c67f0d820b742d58fa2904f209c480485b956a2ae41258ab68e0f1c1c0ac485781da01e242ac05700a21d0a0b2c16302ca2bca237c46f165d214e72385b7005921462388c7a909311bc63d483d809e394428248239b5639b218bc3171ce11fbe31b86a30822234c787475f82d63bf40b28b748a5b2b5c5b8875f0a5a05a4566475f96e21d7c56047bf857223fa3a7c26705110dc63df87c4854706ec3f781b881b70dc406d8d26850b0a8c7a082848e8b00743a2472d93422254411874f12811bb6079813b0dda1cb2417c5db1d8d20ae60584111825209e15c88b680cf0a24033828a8fd31fa47d6481189763e1a3f7c1cb06e11f362de85f1189d1f2e02b80348f1724dc0f488028ea7243c099885c821b028c08646ef85a64082374c4c70d2919b66d9838a88c7147c23145b584461f2a2c8c26b03a9160e0488752867b19fc346833c8adb09ac18742eb9a5215ca0eac4bd0fde0baa050c73b014207c40fb85f51892075438b40a1865e1c4405043dd89d20f72050c5f518920282068c4c90bea0cbc6248c510152395c840811917522acc2f68e4481430cd42b680a103aa03422b6c4c9064615b47904579873e13822b6d08102323fea1cfc0331ecd0cf668c839f20850c76115804083ab1fdc85e414f99120a8c2c840a7863a09b40a780a701460e9c04682d503aa0cf43fb83df0af1156e2c287cc89fb17ec3cf878a80570f8c01685b5005510064f289430ab6225c20089df0082268c7ca89d70cda27644a1889712121ffc4c584fd1049156e020856d0a9e00942e38c8d0ab614642c28fc7002915b602089a3112e10044ef896503ce32aa200c9430ece0f864eb8f9f10490c9e06083268533094414c43a78a3e0f820e3c1c70ddd0dee19283a685d712c41bd402b85d600aa14cc4050ad902ee0c880ba843b03bc10e404186621b9440889090082160c15f82990b0a163c200429992120cbc2c18041057e0cd417282988b071b94408832312121ddc02083350c060a663fb89e480831b944088909104e17d40208603066a17bc14c84eb08030cbc19a83230e2e02347b242998bae2ff415e40418bea1b944088909065e209c74d835306660cd40c885c70ace091c1728bff182a2f8415e89e5080230c414c85ef0842108c2128579185e419413c80f50b062db4374804119d1209e372881112120c8c3bb86030e2e13ae2758f78903f17d43cf4819837604645d448118662242440c83210bea250c1978811213a262c44b896513b205d463f481991ba3544484832f0b8e279419a83210b0a162c17285671f9a1c5c15e8adb01f20a2a40acf9f13ed1916016864507d120464ef88971f2a275a407c55d116d12c604780930961116e385845a8cdf03ac337466d867619b2406c0bb0fa1202e263801d027202f23adc44d1c92409c079875a86530ca480a480984821c5a232c13308ca4112402c103051520062f1828a8fff3c94028814e87a714cc58943439a560f4a19cc34306711ff66838cd9050d0e461c88ccb0af11fee61f8f7308f11fe663d8df68fef16342c580e0858f013c16347f5941622b40f389b6846710dc11947f3886631d23f4cd9b0b251f8628f838a8f071e0c2bd47dd88b2328a3edc9f9090a282a3eccdab1af2148a3ebc5770af2147c1f447cf8b1615d21f7c03d07dd19b625c866c86370c6c0ea81d88f9b14642bb8c450a8d07560ea831a8f97431414147c793c226f23cfc58b1fd90f861f0857a8dc3367c37047998f3211e2347c68f0f3d1f0e6a8841d0f51161e28c85868f7f08dc3eb45878df6161c01a47b58a321e223d3cac304962b12243c487121e12243fa479981ba33423a2c03107191cde21788da8d1f1a3c12687988cb319643a2452b8e6e2c1a294cc1102ca2ed2293c5270a5214ac61545279816149c60b4745984e30b4593473798160ec4607416197d62cdc0b08bbc8d4f1a9c7828b0104a22fea353cc070d4e2fca0aec0550719009e0ae8251004d05765cc815d176d1c6e06580db0401181e07681ee876f0edc30346598cb22c941d68b228cb30ed46f34607965230bc1d88c2885fb404417e451b9cce146c38d448b9dca25a220fc091011a3b5206fc045160d018e0788072804b018c01288090926122c4b1896b0702259a012c063004a) (ReplayFast.packedGroup 6 0x1672081c05b038613d4203862d04e2180468581ef0572215a065c00b0196088418a826e8203026c0818b68813702fc609809917b6041460784f5080e1dbc07184310d72187c04d8101172e02645ed810b019206440ca81d88203041460780bf182602645ed84f5080e1dbc071803f03323fc404b40998236188406480cb019a15345b4810101322c1a08dc11b172e032406580cd0a9a2da40808b070ede342c2be814d82d6304208dc00b00aa046c10b822c8237032406580cd0a9a2da40808b070072041c3b780e317ee1fa42b9410b817e002c2dc849b021605345e684af0bc612ec1248b69032a065c5ed8b970202041c08d805317ee0a2c458411b8016126c085814d179a09245b48197172e046c05f844f1b4d092605f800b093605342278bcd0216064407d8bdb03262e5c08d90ce829b042c0c8857f0015042e0828c0f017e304c124814d17b6040c5b480bf0216304a0a6c105181e02fc60984070016038c06484f5038605345da84cf0d2619940f681631821040e00580c90206053609082f702b1040e0828c0f017e304c07d8bdb09ea03f460180f90ede038c0668bb5069e0a9c330865d1a161fbc1f58c0b0b32378c29b8c16817f04146078103017e10242028403182e302c6068ea508ea30546088bb5082a2c1c294814c882b04143908c0e829b30540828c0f019a032c062814d17b61904209414d960e041460784f707d6184430b86370c0205346ca8d71021e196c5e643eb960e1dbc2be885716d203f43ef41039822002c0818b0707d605b4294816b17b60bdc6b78b96820704146078103082a300a1f5c00b160e11bc1f58bb488df0414607846f17b613dc3b780e31c1a002c6ca8f4f179911be005876f019a0324065854d16d215f4308863708de2ed46ca8e77179911be00583eb85ee04846ed400b87d62da40828c0f01fa300c00584158b3217b460b43eb87d62c1c3b78ecb018a033400580cb082a2f6c32083eb160e30440828c0f14de14a40b58b97022e11d42388d7909c20fbc605441587d62c1c01c8c1100161dbc0828c0f09ee0a6c309861b0c3e1afc3b78105181e038c0648f0d012e10c45cb840308290fae1f58c0b0206300c0058105181e0334537836b078a11bc1b943eb820a303c202810117b63044005876f0f6e1aec35c8cfb0d62187c68280f916d204045ed8f0d172e038c064809707d606440ca849b03b307645e643ef98062fbc1f78d291e990fae07180c91e1a025c5fc8748801704146078c130492002a1b9c5a1182909262788c108017304c1b98c0b07d62da40058bdb021704045838105181e101c3b780e308621ae430f86e6801702140308105181e101c3b780e30216002c6c7410b8216041460784070ede134c583810318060a3c600866f0d761ae467d861f04924164606424981c63d345f7821504920c6429e809a89a7041460784070ede038c26b80390ede342c26c410b982e042c6018103020e01842698105181e101c3b780e30b02135c3b78cfb21f1134e583803917b602140828c0f0ede002c30884d887d70dcc6058c1307d6304c606836901f62f6c0e180fd180601840828c0f080e1dbc07184d318023c8c13844d380a2303407e80f9020a303c2698d3107df2c1c5fb83ef17dd134e1b48105181e101c3b7874c87d7041460784070ede038c21880fb17b601840828c0f080e1dbc35d86b719f60fac79d800a87d703f460180cd14de0a4c1478c17180215c41fb8b8507d50dce60984d306e514f60ca8bcc89a7041460784070ede19bc35d86b91a16187c2698c0301fa041c0818b6917b62c1c01c84d985363042269c76f14de0a4c1478c171802134c5b48f4d17de085475280570bfa2c1c080853d09b22f6a29ec0cd018a0dac1e28035075214f46c445fd8bfa15ca269cc01055e1dbc0828c0f14de03e407d8b0717b61e5460a87df0c5212d4189834f17de2e5c13d84d28f2b3a9460b4373820a303c609840706e62da407c80fb0cde2c1c5ed8105181e1dbc07181e1000519be3b78105181e038c218400380b61aec35b8d0b0016000c0394373820a303c60984070ede038c0428373176a01740e48c5c86e704146078c13080e1dbc07180cd019603143ca8bdb0202448c583805b007219bc60683730f9616745e687b9160e00e43b780e3018a2fdc3f18ec88fd335ec30947e3823e29bc2398c1109c205ac5cb47cb8ede041460780e31b1d19be5838039020a303c3b7866e8f2b304c0e18085020a303c203876f01c631740ef876f020a016c58383c50a1e1e523b7c105181e30441dd83ad07722c1c6058c1502063a946018599182d1d265cb8415882a3032390c10308271684601410b820a166460741058216305c0828b0708263044389c3bf076a30547528c0a8827104c0828b0701fe3b2c5b44415832206545e681191e39104e0828b0702122f6c0f0c16d1821026601c80e30131042e0858c0305260414583805b01fe2da401c808502122f6c0718a6f082a302c2098c11076a0a6c30886130c321abc30f867b038606fc0e08c13179a2ed43898bef012a07845fb82ba8e27047c0628ddb05ee214439044d99e1a2e5a20ac3c10216300c1498105160e03fc5b48039010a04245ed8a6f182205b420a8475176a1c4c2078c0d07e2315426c843c8e2707041b580e3018a1c4c78b8bf7021e))) (q (q (ReplayFast.packedGroup 6 0x302c60683c30126305405f841280c7045c0a04001801e015403e805d181600040e28bcd033e2e8a02ec0031826074460780470132002c1e183c5084a3054583874101e203841469037179a067c701832b040900066088c0f008e0eac04c80010026184402e8063160d0176695800f9822303c02383ab0132002c5ed80f500ba0f141e7807b181630545da8405001e070414680130cba30d42d08347192e300a009c6a30c6e0e540098d0880bb303c5ed80551822011c1d58b0700ba04740828b6882b73444606411d81ea002c05683f7181a100c21886bb0d72342c358829b001300241eb405d960e303c5ed8c11008e0eac04c819102062da40d18bcd037e36c4330863b00ba0782081c0f5013200e467a405d83222c1c0018c131822303c04c81a3179a06fc6d8860108ea39cc605400380fa000c5da8005822e3fea001c0030322303c2038c1109e2011c1d580990392040c583805d0c6e056c6848bdb000a08ba081c147099a04740234003981e101c60884f1099a0154023807d00062f6c1048bb502b6017408e8b0680bb0eac04c805d0206302c1e18c1482b7072404c86370da636542678bcd0936075a081c0f109e2184436480790aba126202ec0f1039200043f78f348007303c2038c1109e2133402a8047075601f404c80f50386000c5da805d0e5e2e8c23e8bcd07860f140818d94823b0f1423e410580fa02645d1853d0fa5000e60780f5080e304427880470756002c03d8b070862070c07a80990d761af40018d0b0c0215f403c90890c0e2da41588bef19f2300a081cb07013218ec6408cfd0c2e0a342be807916d21f7c080cd1f109503762b58f331829011e0828101181601f404c8c11008e2c1c1da811d020632040a28c0f080a056c0788bdb01ba1ab430d857d21a62da206ec1011816015403e809920b20e5460680091c9e01cc5b4861301ba187c5e680971b2a06441048bb482b710141da87b70d7633ec685839500120a6a0a2c09907f60fc45b480d3181904760808c0b076a01f404c800b205e0db460680d320b22da435481b51c52068c3008bdb03222f3482a81bf182636c421f8c0e820b01f43a241038c2e02641da8e730afa303c1fd8b688203015403e8d8081bb04640cf90b080fb02640ad8c0f18220374081881d00fa302c1b5846902b6303c0828b07182203740808bb5020602640058a6f09ee13c45ed8c1303a2403c08e8bcd1b2a320430b857d16d2069c100411d80aa023c0cf81190dba0512082c0dd008f002c023410380160eec0238b06820330440ad8c0f001604041dc83bb020a3052080cc1102b6303c03e8c0b01ba026423a8c1309e2207203ec0dd1822056c607809900160e4c1d6844d03f6045c0bc84f709e22f6c609807d03a204745838b69040200e40698191020630346e7810083f7113434441d9813239cc1618c8117b636540eb8bcc82f330440ad8c0f075a037404c881c81bb07641d58c1102b6303c22f8099001629bc1c083c3181607ec09c813718c60df45838e731902198c24a84f709e22f6c60981b503a2067c5b48bcd01a636546068bb5012603740bc870683f7056c0ec83c318160eac6088c0f08be026400583cf160e39cc331849509ee13c45ed8c1303a208020f0cd95176907660ad811b1f9217542aa8c1481bb0fa41f6906b01ba1ca4668847c8353002c0ec415b82b6002c0d481d9882e110a0d4c1a9079a2c1c1d5815b0016139c6058c1108be30340ec8c130836110a0ecc369013207ec0698bdb036a2da20d4c43d02b7002c0ad8c0b08323eca0adc3811822002c00a83b3182a0ed4082cc63160d03f66ca8bcc81a70ed4062c36908161d342be4099801602645ed80c5181e056c5838c110a5205ac0e68b971ade03f4082820705fe206c22680d31ee1041604c8bdb018a303c0ad8b070a5230440b58b97022e1c240d48a6f0a1503f604c8bdb02b62c1c2948c1102d62e5c6b78117039a0314607800b03b210d407e808f033e0cdc0c440fd820a300c04c8bdb02b62c1c29481cd018a303c0ec8435001618fc600828f0a0e304c27780fd16d2039402d8bcd1dea071c606836d0465076604c8bdb02b62c1c608816b172e002c29481cd040e0cc46b741679a562f6a0adc0c5029b315c60740fd81322f6c68380fc81973c6430240c58196341c06240fd960e03f45cb8529023b013469940c5960e032c04c8bdb001629bc062814d172d03160da81a7198a0ff40628f188237002c872410b8b2a305a065c0cb020b02646e78bda81fb053458340cb96d2002c60190e5160e00e4065819118220eec08180fd06e5040e1b6836b181a1c7c60540fd8196002c8728b07182205ac5cb8529022e0eec0c88b69007203ac07e83c318161c7c606811d0203024c6058a6f09c20fba07ec19116d22c1c01c8a6f02ba11a404b86211a1615cc5fb80f99da615e2065c00b21ca2c1c608852902d6323c5cb40c5839a14a205fc409080e305c3878c128133002c0f08b0701322ed40ad8d13172d026604c8b9702d2304204dc00b010502660f08b0700f6002e06280c901322f6c04d8b6901f22c1c08081910016059c39e8b97009a1bb2005c09b16d203e4583805b01fa300c05f8c1301322f6c0e18105181e13d4085840700161dbc07180c902063004065827b17ee215c30886170c020c5c0f78bcd056a) (ReplayFast.packedGroup 6 0x2da2009c261180100260008b9700262f6c0cc803f012e304c004827d179900260098bdb00022e5c0cc8097022606fc004865f18aa19343814013982202640388b0700ee302c1da857d002602fc5e6401380e20f540098c13095631541ea80710026304c255807703a2025c0c88c3f20a611ea03bc3d500e2004c60981d1001610845838093000201dc5e684ab00f2025c0c88c3f03160634092832b025101e604987b30c2901de0008b97032e01f407e407180e2002c8784071800202b46058c1100022e5c04c8c0f012e06440cb8bcd00e22ed41e48c1309e210140e4807880e3072c8298c7918e2047c84d8e4a807f00045cb803f1822026407381c3033213cc6de4013960e03946068c110026303c2788b070776101c04c8001172e00ec031c9cd00e5004e005841700260fc4221401387e230440008b97160e00ec04c801300e2184431b856f176a2c1c0498001172e00ec04c800b043e134460a83c1181601dc6b98c168027002c10f84d10fbe212c1e082c718162da40318013179904060008b970076026420b8419181a3a5460540b9a05a01ca04bcc0f00022e5c01f80991822040408180970e022c1a04bc00b21e2303c60584051822040408180eb00022e5c01f800b012e18843138cfb0d7e10c43db84f117b6304c1cd80b901360f3c60a85a10a4e0a846014103875a01f460541019822303c0008b97007e02640058e85160e04041d58082820302640008b97007e303c6088c0d1d0a2c1c005871f21e2302a07ec001172e00fc04c870081bb0fdc0058e2900023c2c1fb836d00a20e3a061c3ad182101f61d5800b00fa020c061407d87560db400580dd18b6129403e84d1181d01f621583ab000201f4724804b071103761d5800b07e2020c03e4085810a00045cb8099001604440e48cd31e220a3431c80190c3e3c345ed40c3960e030c1d580dd07e201f206ecc5b089e0e1a061c3ab001630441dd8c0f18aa0fc42558ef5087d02fe309861f00022e5c0cb8e8281633c4c5da400980022e5c0c98c11017e00045cb81bf053a303c0049055182611d462a8c0b09360ed413b4009837e00045cb8113176a14d4327800902f501e60888ef680c7105c277809300022e5c005803f00c62f6c0e58019051a01e405881c9176a0a942b4811f1806030c04b819103120cdc0d940c39802000430e867306da31541f88e4d1cc643445f74079810a000403c80e5017f2c1c056c36d18aa0fc4726846080f3104403080090185018e042841100c200045cb80990016070c073819919ae07b414686610e4a18ec0e98f111769004e0008b9709de065c0008b970226104436a800989363152002c741001616842ca8c03068a305a000c005181e00246058c1118ae2c1c1da8005181e315c58380130a7e2da402a80990afa184430b86370cc6000422f8143022e046407e8bb48003304400084ef01321252002c00918163044009809900160eb403c86bb1a16018c60680ad16d215f400240ad87ee02b203cc009181630441d68405000213bc05f8079160d02fe0058d1280f303c4218406398220eb48654009801201e458340098002002460783c11e920372004c00916d2026460883bb1d95002660880130132002c056853f07ee303c606840300f22c1c07883bb00c61aec35c8d0b0d620024039407980aa002c8844063802614fc607800b015a304400084ef01e20eec03d404787ee3034201809907560f141e18b07182a03c403d86bb0d6e342c3578079051a04041964013808e2da40d38bdb03462f340df81910002002c00983fb023a018c043cc57160d018e60584ef013203b40f686610c02342c0318bef211201ae1da8c1080c7360c1fd8a6f1a7209ec41e8c03180220ac3164013808e2da40d38bdb03462f340df8087032200042778099181e03d40f686610cca342c35f8063181601842028cd700262c1c2958857211201ec1598bef058e300a009cc0f00c6302c202804716d2069c5ed800109de02640c880f5001630441d6801280c7002c03190f1160d018e0238b69034e2f6c0d18bcd037e000427780990322303c07a81ed0cca1afc3308d0b035e130c035806310ae42245f78df300f60b1c3ef83c30ad501ee1fb815a80c7018c60740478322011c583807b17b602fc6078063020502fe05f8bcd034a01ec5ed8047160e00046088191020904761e08e9e820b00e40728a6f012e14143118c130c02415205fc07b17b6011c583803901ca00040c884ef013236ec26a407b808e2c1c01c8191000202640cf8bcd1dea01ec380807d981e018c583407b81ca016c27780990a0e31546098c11181a034c0e3849d18160a34395841903e5018e1dd8c10808f059c62b8c0f0002011c0058c11032213bc04c806318160eb42028013802601ec5da401383820a9c009865c80c70154884404781d60532007cc5b08ed00166898b0680070a3407040018002011c1d58099079a0f045838c0b00062ed40028c0d018a41645b486a90a7e32040d180fc800b2c1c6058c11028a06a2001c07d0009000603e805500c62ed460780031826011c1d58099001e302c00083cf160e0764739849b190236545e684ab02fa3032000cbb51822003c0238c0f000213dc1a18bda80bb10a4070400f981e000460884f717b610b402e4001981e011c03e800f000a2ed400084050806)) (q (ReplayFast.packedGroup 6 0x1a5c34c89130cfe1be400585cb0b4e0f3c58b816b05ba1dec1f34017802615ac008882705820c243f8816d079e2c5a009c82700120b041848c228023209c16083091841002e26084c3080100264078916800b2b745e382511791000e014802f06dd000604c811b160e00141d58001172e00ec00883c1181e03c4039861b0d7e0024606840307863054608800317b610c42788c1303a201c2002c11b160e002c60780f10012303400880051d4a305c207836b00022e5c01d809918220eec039861b0d7e10c42788c13201e3854410400b8022002c20c844114de002c008801916d210640048c0d000a3a9460b840f00062f6c0008b9707f2004c5da847508e6304c256844509de142c00b8bcd03423dca00bc113032e2172009c00b002200645b48419001230340028ea5182e103c00b80131825005e08d8b0701ca00045cb803b013207240428f111d022f32002c11b160e00440058c15000a303c62c8017176a00645b480af00022e5c0888c150e82046c58380090132002c2be86110c6e34240e48c13096e127c3ef8e1511b100661fd8e9e802f004462c8c1502362c1c0578011083230543a0811b00062f6c0058d730ad2151c3ef851911b1001660a801100062f6c00b8bb5039a001200bc09902362c1c60a83bd00022e5c01d80f100e6184431b842b0022000c5ed800b1e2236540e48bcd1826109401f80188023004462b8c0b160e01ac0008b970022005c0048c0d1816000c5ed809914de031482c8b690d5a186c80480ef06ba300a008c0110756026c2954011802e000c5ed8191012e2da4607801100b603c4023405b8012303460590590d5a186c00b800317b6064404b8b69002200045cb80992012011e6608b06802f0044605800317b600246068001172e02640238c0f002e31c4583852b007603c405c4017808e303c0018bdb002207346058009181a002c53784ef002e016c5b480eb00f242ca02dce0f07fa032a00bc047181e00246068c0b08162c1c2958016808f00440018bdb008e141c2848c1300b600246068001172e02647038e491c0a2f3424e880c80b7000c5ed800b0022073419881fe808f000c5ed801100123034605809918e22c1c60880d300f5005e0008b97013200ec0788062802300246068c0b06d2102c00890cd0c7100460048c0d18162ed4023905907560da4205801100022e5c088806100062f6c0458099001629bc78889051e1e36540de82e118262f346b08bef00860f5c35980170416083c6008e5f0d6a0c6472e835706a20d64274818d03560a2a023c009181a0da420590cd0d4900465da8c0b001230340008b9701322c1c01d804700224162023cb0700d6302a009c00318d22f6a008c6a90d5a320430d86c31e21000e001807716d2011c008805b01bd00460088003181e13d407a8009181a10340e1808b00022e5c04c807d19fa18ac66b86750322064c5e6808f0006303c07a8009181a004420681c3011600045cb809906d6004c64f8bb48027000c03b8b6900a2023408f8e09006a0c2c18c820b002501f6001807716d20144023800100fa2ed40438089011f000c6078c0b01860024606836919f6000c3828c0e81130dac3454087800601dc5b48051011a004460784f501ea070c266800900022e5c04c800b0cc207b40f7819103260ad40558649179a300c13c827f023e3dcc22d8225095901f614680030022303c27a80f503860264005807d1806021c31d8661199d021e0008f13172d01f60008b97022200440018c0f09ea03d40e18099056a07bc330863b1e1d011e0438c0b0756000c03b8b690022303c27a81c3001230340458001172e002c1e28c11160e016c044804700f9021e1d58009181a0da40088003181e13d407a840d08621aec67d870480fb064471440038022070c0008b97013201f40018bb51e2618ec64086610c2e021c14680b303d60d1c62b8b0701260c4a043c01100062ed40008b970222021c1d58009181a10340e1808b0132334c78b80ed1806128c583400380fa315c58380ad179a023c0e98c1101da016c0048c0d002210340e1808b0132002c27981010006175a057c3bf182102b658380ed00022e5c02d807d00123034008840d0386022c04c849d0c66154c328864b1abe197414681eb068e024e1588de51805021e608807d0022070c0008b9709e6021c044c03b053634346b8407d80022e5c0c8819900f714fc5b44011801230340008b9718263044008840b0806103c6058c0f182e01ec03e8b0700760a6c308863708ea02c203ec009181a0044201814c80f73044389808680f30eac04d401180f2021c60981dd001601e420d863f180230440048c0d011600045cb809901da00441da87131816305c23a82971ff22ed2008c0ed00022e5c01d8c1300f2304414d86130c3e004470b8b688023184c31a86110ce6342c0768001172e00ec02d81dd0016106c31f8c010132023429f84b70a2e127c0c88c17051a300c131808904ca398c00881bf026901e66088c1300022e5c0058c0f00ee03d427b8b69011a12dc60b8079160e00ec1dd829b0c22186c2cc80510ce61afc601807b015e0b1c60082f317dd01e6607800b182601dc5b4808d096e305c2ca8c15079e01dc0228b6880ef00045cb8199012d01c63a0800b0b421654601874b182d00fe60a8c0f055a042a004c00901ba) (ReplayFast.packedGroup 6 0x2382027c5bd027e03741c08385009e01de07580dc80c310ec3d74011800a0f6446e4007918a00160088005000e200c17f85f90ba2158c2de801510da01bc8128061027e02fc379853b0a6601dc24789531786420a03bcec5027e200c2de86a71b120d7c09d8af1178607944a940618bf217442b1902510060054037807700c22b2a03bc48f0912254c3a38948800f00142fc85d10ac6004481285f90ba216f403b83d3010a001c02a9082800f17e42e8844d08f614ec2b18ec5157e02cc0038824810b01dc762813f010a0d54296408580ee0bfc41688070faa1194225813d106901de2fc85d10ac601dc17f8ec50bf217440308085027e02e42b185bd015e0d7c0d9871b08b23cfc6238064815f02bc06587451bb5032e09f8e07002a3ad423b80cb08b205642b083b1173e13cc27b8ba0815f04fc70380150a6611d40738eb502b215840658b9f015e120441640cb907627bc4bb89fb015e02aa05cc563070d02162fc85d10ac63b1484b84c520e2343a030c5f90ba2158c17f8ec5074a04ac3ce8abf089a0bd41c590711fee015c29d88251a1e001a02cc38d00a20a2a027c5332105010e28c83a5157e1ed4262902710be362416a82d8800f14b41af8058800b03442fc82ff0ba2001400380cb089a17e42e88ec505fe0f0c1e78ff706a6010a003c5f90ba20bd476282ff000e0014008813f06a6010c687400780c20bfc008813f000a03441d580850a5a037c02780070136210440382371d962b12027c13f0bf216f405c839f009e0a041fe838e8173030417f80b9057e19247c340b980ca30ec141406186aa3b12021c02f1e7e0914032400580221e7476282ff01a217e42e883c307960f3c00880d302560eac2de845f089a0e04724838311f63fdc23d85e307ea043c70390630172038c002816b10490016021835f0a2a0014145885b032e2162021c04321860544002816903261f52021c04302561a3c33b80f101ea018482c836901fa1a940798b0c81eb2bac07a8b0881fb018482c83690e3e1a9455b80f3841a17fa078cb0b01ea2bb2071c0430d4e0d7c8618b5f01c6093455d8b2d16621c7c59940e3983a306460d871f16d502e60088ec505fe02e43538b0117960d7c1278bd6817304ac76285bd0b8e038c57d8aff15fa2b7482c86a50d52187c33185c1092e2ad40b485150171038e0b5803b092e198c30b90090536038c07880f317a9034e79f879d089a034a07ac16906e103ce1ad850281d703cc09f83a9201e11343cc40dd817e04fa008c01107b20372073c1210df5016602c86a681bf14b43f840dd8bf232f40ed8386802300441ec89e28023004429280d18bf21e12008c0dd0eda004417f80d10a9e1fc448688f9046e039c33e86830d8a03ac2d480de81d70bfc7d184851fea244a073c2ff01a223e47be890c81bf0b242e286870db216b4173852f0892051c3444011802202162fc82f50ba1004617f876d01a2039c11b85251d8a0d541a980111f0e0c8c6f4881f065e1c5c04f86030a3a3cfc743837a80233b1417f824706aa210c04280df02da0042073c2ff0f9a259206fcec506aa0d4c3538f3f1d0e343c29640dd87b2250a069c3c31fed03462268f2d01970f0c05f40c59e7e3a1a061c9f513f100662608018804f009c77d8b1c804f1cd4013405980ca1d7c061815f00b1019603287a704ae09445c84005800a2b841258ade81871d7c77d401180222b9469a816b171102fe2268362802300445d240b997ae2b8c0b58b8681672afc41140b183062f3c0a985e90aed02be247848913dd02b611a812f0262211a033ce490bb6174a006c067001902ae11d875680ef01dc7a44003803a000a04dcf3d0509026628c8462812f12ec1ee40938bf60c32047cb5b0fb5022e1d584868113329c25f844d0f12425c23d86eb09ba08a43294077994e354403b87ae810f39242ed85d0810b0d541238ae5161e05a40b18ac51a6a2b4203ed0c700bd01ee18482fc80f31fdc1ce40779ab616f426f80731a1e048c0188f2b08ed01ce23e90690a6e0dd2038c83913da12244e4406b83fa07d4199824301c1018e1d190670b65016e0ac81210fb900fe0268119034604ea015c2370001004e00b88f51286255c4a4803f00260cec015891b1972253a009c0171292255c4a18803002604ac02d894f1976170c48d8331002e25244a18957002604fc02d894f089600fc0958e4310c2254c3c584ff0b363dfa02dc13f030a3fea009c017124e250c01f894912ae200c02d886d00c6004c81982fb129d018e436879d0ef6200c17d894f0cae13f44a9405b802e250c01f877b12ae23d426483250152395c0dc81df0396016c031893701a23cfc05e40638dca173c37e86ff0db61a7c1a6859f09fe21844a9405b81520c94363830f0e9e041c34084db0fee0f7c2f787f30bea081a00bc3e100b601ac0318017007e0cec05382270f46201c7cf896880d72054421406387c200fc035812b00c61e72035c6e50f01018e1f0805b059600fc031822705b61a1437f86e50b9d018e72b81df008e1b1c34682af0d2e0d341ab801280b71fc47cf890c808f132419280a906220c3a01fc47f0e66114a00bc8131f3e263a009c937134e3e7c40b400f9606003a008c5dd15c9002e48b80090022004c2b580170582209c0054019886e37c2005c22b061224043f8834d0922)))) (q (q (ReplayFast.packedGroup 6 0x360148003018216fc3b38021001a01f401684c70e7600bc00d8e0700620a8c03380a904f21f84644877300d900c600d80c1005a1d9c26380210e763ee42df8003001a01f42268139026e00fc03d84e104d61d4200dc0c1005a1d9c26380210e763ee42df8003001a01f422686e9096600c409b807b09c215b400d4031898e1d9c021402f818200b43b384c700421cec7dc85bf0006003403e802f00621ba42598033006a04dc021c23f138641b2018c021005a1cec2df8003001a01f43b380c1006204e409b803f009a01ea018c02f005a00842df8003001a00a40338738805f00b42df844d0d8e0e146d7402d804200c43da802d000600a402585bf001a01f4060802f0eee16143058035024a12cc02e8e150086316a02ec56b214500c60068021005a000c0148030805f00b4001800d004200a401780318b7e01f422680770cd900be157802d001e16fc0018021001a01f40258767005203042c28c8916fe1ed428c860b04be09d413c803501ce04946c48307040601fc777872310261f2468b87c4805b0e14025802f13cd003e01080c11db2013c15f800f013a015c145400f818216fc2fa84f9001a00a40018738801b0cbc010826d022a1d9c0148003018211342df800d098a13e417d80a7074e31ec02b83911d9a11442f5805d06810036010800f094e003472385b70c190036010800f1c7a00342db802d0c8900360078183004203043b384c71f72129c22685bf00be0adc01880a500ae003202ecf731c8e0b5c19f8158801f16fc22680210ffe31ec00784b909661b443b5400f804209b401480c1089a003c2ed846d06363ea42db802d86da00b2007c26d0f3e1f5c19f85ed0ff6003c429404b9ab6001400183008043000c01080050ea900860018a0f004a03042fa84f9004210042df844d18f608b450780c1000600942fa84f9004200be02b84008043000c5078025098e0082014c0030b7e0e041c1804b0b66018c01780290242161c4f2404d9a6e0a2a025c04b0702000c22689e7128632344b2882509f604ac0968f2d112d012e001844d000a3a3c2ed8e4906c60f0c7f540338066006e290801a804316fc643401d845a086400dc26b00d9006601a82d504d1000e0018057089a16fc6d7800380321aac198805d0042006c00e8747000611342df804d098a131c733820308021a2c3fa804b06122f7c3968be1077e2ba2026c44d003a11b2010c021089a00746d94021803600642df87d90f110076001801b0032030422685bf0102007400f8021009a1d443a18fab0a4602142a0903d06520c2200ec081003902160408796803b030476f801b089a11ec23c836b201e11342df87890a3610e400e408181823b7c00d844d0b7e055402a8d79071600d4111830f008901762b580038182000c2df85f10bc9011600e813a8007006c00c80c1089a16fc2ed84c5098e174c2e887891af2000c29187f9003e16d2001cc7d07a6000c687401b85a60b4402e801b011a00d41bf836b06fa01143b3808505fe0ba4040408580ba0b44169801b011a00d41b5844d010a11ec1768d5a810b017416882d30036023401a876706fa0dac022837f0612020621e856b076e005200dc05d05a20b4c00d803500320b3c060839f0e85006e168805d0182006a02ec2d1059e00640608854803708b476f401980ba0b44169801b0e1601742db82d105a6006400d80c1089a16fc2ba857b012200d4235836b0bca179c23b401b80aa0066726801b00ba0b3c00c80670b6e0e1462d857500ae3a94200808713cd006e00c80570032014400d406d8f0615da00dc01900ba03043a7828b003611341c1804b002a11dc23d815705da108c32c40678036030425380a51016015c1a4874f030100663a3805d05a60b4416785b7018211340368edf006a0dfc1be870b06d615d42bd826700fe019c04084c7094e0d2427180bd04f20214093808903e200641b080cf0e320be45fb81770aca005439b8c2e8113270c3f68fb6810b0b4c16780b70fda063a040c05d05a20b4c060806d1dbe00d41b580670b6e1c2c2ba837d06fe1d1c2008081040600543fa808480cf113480280668103017416882d3018201b476f803506fe0bfc0404085810a01fc1d8408586f21e4203fc045100a01fa040c40113cd01b602e82d104590176198805d0e8e1e2428f85210f6a03042268f2d1b6639242ed808502aa39b476f8401006a0e0c101843d0f0a1fd403681770101021602e844d1b661d1c796833104061e2423d8099078a14b441240818f8e2fa203dc0351f7a04ea02ec05d018211342df80f91dbe015415b405d826e0072018c0c1089a16fc80d8e4704da046401f84e10ea1007600e815520ce0f0c1988155005e116431782d31dd601ea00ecf3f0062057483885bf02aa419c262875b00ba0b4c044815505a616fc8338459098a1d6c2a08c7d003a020402e808515b61f9c0088eeb1e6502261aa83090112080a042c3531dd60c22008c16102ca004202ec45905a61504377404f903e1c5a00cc1d100b9004656c816d1755001e247804e800b001400380110031013e21787ac8033237417f85f90ba2013c55f88e1010a237417f80d10fce232c164801908ba23ac39f88e4810b1f9c46e82ff0bf217440278abf015a32f400a80850912232c05588e5102222da042c5f911ba0bfc2e8804f157e) (q (ReplayFast.packedGroup 6 0x11c077807b036a07e4520407d84ae0bac7a6407b808e03bc0728a3080f3011c12a8253143901ce292855480d718f411540638b7a3cca030c5bf06da0fc41c7404d80ae011c2f085bf04560e7c116838f07f6013202fc5490aa9013e7fd8a3c808f013c198804680b316bc2de854f0eca3cca027c047142a013c02d82bf0bb22022023c04700b617842de804f0b5e16c414f8d6b07e6429402c85ed1f31016e2de85bf0026245a023c29f1a4e013c2de8de51ad6325c02385250b7a16fc1d583a3061230145198a5515222a3c20282c30736293435281550c3e3fec7868a4280b316f4023c56b1e66011a027c5bd0ace16f42aa804f06a62a4a029c5bd122d013e2de8555008f0c2454940418256011a019c00d002500a607482ba803b007400989f900be004c6ad89f8803b20b44708029003a269a014c013000a27e200ec9d7121a004c4fc894906761f344c781491135001e3ba86df000d006618f80290322003c2e3818704da045401785a305123afc2b388ef06062fb420f839f1e7e307c5b68001052a08443128b29009200740588018805f023404f80a50066060c0bf807880530094007c335005224540148331001e0c8c2fa802f0992179450a80a0805f0c74014c331001e0cbc01481f71d3600bc3bc804e805f00a419783311d36003c0fb8333064600bc35a87170a9a42640068760805f003c1988029065e3a6c27583c713c900a61978331001e0c8c2fa806100b600a4054802f00821624120879b0b961bdc4ab833d131501060668c4d0fee16bc2f784210f9d00be00784c7005202a402c4029801e0cbc198802f00c6132403581b100820e7c1138053003a1624014406b801e00bc197806309922ea479f804080c70c8c40c908080c30c8c76c405b857a003c2e3807a80b301041cf90d0801f0cc400740299286227c4b2400f80520cbc02c85f5001e016c2c5858d00c21c4448484c1086e018a030c059001e00a402d858d0b1617d43c3806b01021ccc1f3806100e61c54417406b898210dc3b180638caa024a02dcd51001f00a42e3800f0b0a146467f8c88801f0164197879b0026003c2e389090fe223d447e83810f3a023c3be4029865e00bc02c83ab002e1624031805b06621e6c035802907022422014c02900b101ae23f879d0b921bdc33f86c11f1e1c9c4a4405b8662018c19a80590f861ea426f8fdd0a1a016a031c0590662018c26f83a308fa3b7426f843b00d6143a031c05900c62454014847e80c70cc419785890bea245419087b112ae25f42e184fb0b921bdc33f892b115640c44fb4059865e022402c85f5064213e4009405980b20cc40448401044e171c6a8800d103601f202cc0591046100202cc059010a171c0bb8089064241f400a85f500c60d7c54983a106f23b6c04381cf0c620af2031c08900b20c843bb8063083a042438b406380b2021483e80151fb61b8202cc0850b8e05dc044832120fa17d4156807f00c6164c0668331084e025c27c8099002a020c7618ffd1f42016204cc01506a6021a031c063012f01fc00a83310bda0204246850f13bd018e2c58089066a01fc2fa8321055a00bc27c8edb057a038408680a30662018c7d0870d1ff901fe1568335083a021419882e5011201fc3c38433070d0206200822700f901fe04480850b8e05dc1908015005e17d40ce8445087a03fc27c83310516089c3cd881b0102172c65a807e81130cbc04285c702ee0cc43cd85cb0dee19fc04488f910b223d47c7904502561d1c486408991ea021419880150aae23e4489889f044e100427d812b10b23e5455f890c810f40941db4085810a16140438914810b35440424087810a354419787a50b0a021412183330bda1c5c289840119ba0214121806b064201cc38b851308020a1c3c79034810b0ccc83e8331065e0cd40428321029e021c2c787a513ca038415e8e6501463d5a043c5f50bde0c8419985c70f4a27944be89570f62170c164881b0b9a1bd434382e30462151c1398e6509d90216197907d0ab62452040c91b129e21b44a98927091a0b340ba8ca50b9101fe68a87a312b501ee19185f506c900be272832f0bea01ec03f80810192031c03d807f06ee020418e81f701921da419182bd013e0134017408186ee1da438b407f8bea01ec1978335018e24242fa832f00f60cd40638401044e035c19880d50b8e0c8484e894313be01f4241848b0186227a03ec9430f46259203dc32f122a279425d8c87096216c404b84af1ef21c5c15f8e65078e3d4a03bc067060100b61988013000600b2039c2bf0e2d019e2de8f4909be354465382f100e6115a02fc0050601005e488805f002e1eac22989d8802f005c4a789ad13b2019c4fd800d13d63d442418f950256228c72b81df0d2201b619d896e80cf00344ca89fb13d63e54451816f13b1005e4a7832f002a265419085f500da019c113804109f2005a033cd150d0a1bfc2e5806701ed01b62a785890aa21b2c50140678b9e124441a40638296100202fc05d140d011e023860f0e6101764a7805d00be27ac41a83470fca27ec6ad83010f561e3419d88a30732265202fc005135901760068910808710bc7f1403f826216aa01ac61d0d420f5a019ce4705ae0cfc03c4031987a40ec65886e2805f0c9425e83d10efe0752016c5c7001500865238a410b32292a00dc4bb190d) (ReplayFast.packedGroup 6 0xe44a5800114ea0a4485a866b19be19e430882bb068e00f41d5855f0ad62a9a000c04712961784115863d0416007c79f85250bbe17642df85a1009a00041a3804f00ea00ec0a08a3f0b22008414c85371489013e308861919be19ec85a82bb051e29aa000c04d0b7a011c2f0822b0c7a082c00f8f3f0a4a00f43088cdf216a0c24000404d8b7a0eac2b587ba807b16fc03a803b0282290a01cc035008e1784014822b0c7a082c14385bd0046005429280090022289450c85a10b3242d45148a2b0ce215ac29b86ad075600e2011c035002a002400880470bc216f4011822b050e00f40268a251432287c50d8079145215ac1d585250b7a0c141708b830ce21ab42cc8a2b0a6e00e2026c0470bc208ac31e801f050e0e7c79f85bd0b7e252c12e825114ea29e42b5804d018a28fc0b58a76809b0eac53c85250b7e1bc480190d114e229cc0548d4502861ab40268a3e807b00d402385e10012008c115863d003e0a1c1cf8f3f002a149400885bd0b7e2a1c50e8a6d129601e4545856b075642fc80190d115122a14054803d1a8a050c3568a41009b186c804403d808e16fc0b580c5148100d601a82151cd900d600a8009008e00a401a8059151500d6023802914ba0024536820d143a00f4008894b150e16f401180150a4a15ac1d58dfb0c22337c11e90b90a6e387454140298b7a002401180150a4a004402385e1005200d45128a190b42166485b8a29145619c42b588b70a6e1ab41d5828b0073288483b90d4806b00542de8009004600a42928011008e17844a5803514ea16842cc8a7914f615ac45b853707560a2c5388dfb0c221a8c6a2900314e500d600a85bd0012008c014803d0a4a42dc3348cdf0c3e184486b83ab0abe013c2b58bbf011900a629280090022285c52d8a63053216842cc8a5f14ce14dc53440238052008c50b825114b5008e12b80228053011c50e8a5d049a29b200ac011008e16f42b385551516167c5534009808e17842de80090ace15547608a2915160054533828304ae22da00ac0470bc2084c0354009802a00240088039001201340278035002a0044014404f802216f41d5856b1d8500a61158525005214e45538a9b14ce095c80640298b7a002c1a3822b0a4a00a42cc8a6904ae00f470e8a9c80532aa454b8a630526095c01e80810c221864351867b20ee00a454f90031471013600a8009002214ec2a18aa70b322ab201ac0150012004401a8039945214e45158599144900d600a8009002200d454b8a9b0a72166454e4035802a00242928011008e178401c8539154e3b0c895828b14ce400c01e8081006a2a8a01cc0150a4a00442d785bd0a8a15ac1d580470bc244ac14590030072298c54f803d0f42020201cc59914d22a9401e8081006b35546a24015808e1784895805b050601a45404009808e002450e8011150e14942ca8a8d0a862a0c1de80472256297425a8405106100262928011002a165c2d08aa90a862a5c895825d008e252c2f085bd14c600f47108a9f20060a2c004401580221684512401180c6004402683c1002a021401a804f00722a82027c0470bc2400c1f8806105161004029403980c600d4513804715120134532803d07822a6400885310a4a017a01ac0630782011c01a80510072013c03d80ed00fe294a027c04d0022018c1e085bf00721d740288035009e00f40398c8b0b7e3fea027c3c10b7e297c039803b009d01ce2de80730a6101ee0268011008e16f45418a5d04b600f40398e208073014401a804d0022018c1e083ab008e0fec03d80391506297412d83ae807301ec12e807d14be28bc01c839680fb00f404086110c261a8430f8f4d146a102c64a4051806a018c1d5804d008e01441f883fb14c22a1403e8a3680a300d4026801100c60f0400a808507561d042a780470b7e020c07f90ab200601440c88a9514c22a141c7803d01020d9c30886170d46180406c8aa5083a110c07084ef03e606f46b88a56810700d4026801100c60f0400a80850756020c0268401008e17841458052810701ec023819100c229845428a3704b237ec694809480c3177c2f085bf06da01843c98086806b013400880630782005404285df0bc216fc01a8a2306da400c1f880610f26020c043c695035a06ea042c54f0b5e0aac2a290a8806b00d40088063078202243a0854f0bbe176404280ff2156110c07081f303ba1442042c03500c60f04510804d142e011c50e83ab002216f45088083032202543108cfb00e641da041c0470bc20a2c2df875d0b7a42c42008753142500d603183c114420da4205804d142e011c50e83fb142200d47a6406380c6004202fd0a900210056008854f0b5e16f402f40118b62004420c8086802300540418085002a013404583cb0021020612b904c80230eac0238a8b14ce095c077803d00ea1844309863719be187c85b8a7901020aa453380471516178410d8011021203fc52c828b1476397404a819514a100460488ddf0d6a12a452780111b2a2942045c0150782022a046ca67008e2a2c7a68a3a8117021400a83ab009a011c2ef85e10bb2022c5458a671536095c077803d03f20e5c2c88aa300aa0182045c5250fd502262d88087883611da042c015079628a2041c3cb155500562de80150ad62aaa00ac04d002a011c2f085bd0b7e0e1c1fd828b0115020610e8a7e80ff))) (q (q (ReplayFast.packedGroup 5 0x6648b84bd0031003648b899d05962114017800d13f2023c233402f908a04c400689f8805b17cc48b802b803e279a012c00d122d004e48b8115005e0cec1978a0d013625fc181802b11e500260098173136e00b44ac87bd13ce245c17d80c1001a001c4fc8009004a2672004c0a90012089c68a8cad0cfa1a0c33f825f0d9a1b1434b82871d323c7c1578fc4804b029c13680570049004e4568959136e00b448b800d13f204cc27787f50696279c34b82fb0cfe001c3ab8013067625fa016ca0b0043245c060802113cd006e00d890909be356c2fb84c10a963b3c5c080671d21006e00d8057073e00b43b3838e805b006c76984528037006c01684df174d00b600d829f000a0b1200dc583003620041f3401b8036130c2608e29000a356c2c1801b005a03ec81a402d81fe14047d6841d06720c0200dc58307cd0006000801a805300043ac4025800202c2011c0011899008600083a0803f000462740198002321a00bc0010bc9005600085ba802722b43fa895920562672008c4bb000f0174009801111ca002c4b78a070e3a1bfc34f86f50d0e1bdc34685c3002226b400389950ab200c2003c0070032281a009c02d140d00460078a06801301040db4007906a005c0108a07003e001c09684930012078c3674007802600440958747000d004600384ef0042254407b8493002a24cc2e686fd0c8e007c0f1801102e1004e010802300262542011c01f017600841d58015002626bc03889ed03c600fc32186d6803f008443488a50926008c00f85a51131008e00384ef0042229407b84930b9a1bdc33f88690e8e2f0c09580450eae21ca010c0071e9200541d58076800f001c004c0151359001e0038009000e005c42782b90fa2123c021400983ce005c2178023140e00241f282b911c9002621784811dd6153c00481e710520ae434d869d0c121b6c250400991be012c45a4007800e20cc00a89ab12a622844cb814911c5001e4fd8009002e0eac451806d000e149405a4007929e001c41b8a05022a2442004c8a30676005401089af00122572010c017004225b44ba81e7004710bc2468446804300540048a06803f04b40988898802b003c0028a06802301bc46040098012153c1708025029e23ba004c009113e089c20084fb02562afc00940098026003447a400180021784004822b009208b410a87fc8013011c2f080090516016a004cd070003002400880470b7a005429280350046000450e8a7d14da252c3338cdf0c22007c1d5855f0ad62a2a00fc0470b7e37ec03a8a5d006e00ec79f8141148100062de8023006a005429280090022011c2f0802904563cfc31e801f0416) (ReplayFast.packedGroup 4 0x244c01987f08047001447a40078796001a002c003027e00044a1802d000604fc018802300420004004801d000a277a019c005003900b6001813f005300044124019800600ec0628031006604fc7ef802906763f6480a8dbf12290056658802c8023004c00c8014800f0044003401585d2005201dc0030471003e1778012800b00140074039800a036a000c7cd000100de00287be806b00141934033997a0002018c5f1000100be0028202805b00143e4402b800a0c04009401b9dd60002009cd5b0001002600d8000800b00140004007800e0ffa001c001000a1d540048003098a2422004c0030ee2002400188f480131d9c22680031c9200240098055026e00ac002812b104e240448987f103d2396c47e402b9f4a054c48a400980060022012c49b0995001e1f18006804312f4003401988aa001a009c0550089003e39f87e505962612006c4e5000d002e346867f1a2a0f6c6db40098012245a000c0010013171c019800f00150006000833b004200344ac400192b20024456884512fe1dd433f8697000226dc0f1834a80130024009899c801300b44ac82cb0012001c4228a0b0e7e00944fc40138026283a000c917065e006400089e6803325644ce83210bea001c00c88ad13ce13e416f89f8803317d40154009803212f45b38009141d)) (q (ReplayFast.packedGroup 3 0x3411586a6801b00040048953090a066a002c031117a007c45740018012002c01c8c6f000e003400088dd000a04c400e4005800e002c6378009007200340008005001e004400e8009090a277a008cacb173609445cc400d800a003c0068131116e08ac032400d8026001400788b305e200dc013400b8026001400d82f505e214b2003c013000a006c004802f05e2001c17a852c800f004c178833b0012200c3f38813000600d400e8007001a009416f87c1002a1a5c1fe800a801b00346398010800f0cec01a8031002d001619d8005003200ec0188003027e006c01189090042005c0d780068047008c00280090006) (ReplayFast.packedGroup 1 0x158001000e00a43f88001800600044a18007001600040028009007231bc0078031003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25028 : (runProg 6 (evenMask 217) (s25028,get4 s25028 0) p25028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4792 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),Z5821,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1977,(R Z7568 u28 28),Z1977,Z1977⟩,Z3321⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4972,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1119,(R Z6494 u28 28),Z1119,Z1119⟩,Z2253,Z3566⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6802 u108 108),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2482,Z3866⟩,⟨⟨Z629,Z5511,Z629,Z629⟩,⟨(R u98 Z1749 98),Z7055,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u56 Z2832 56),Z4340⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4845 u53 53) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z6002,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R (R Z7693 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨Z288,Z5029,Z288,Z288⟩,⟨(R u71 Z1165 71),(R Z6658 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2319 u46 46) u61 61),Z3620⟩,⟨⟨(R u65 Z427 65),(R Z5330 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),Z6838,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2551 121),(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z681,Z5596,Z681,Z681⟩,⟨(R u107 Z1796 107),Z7164,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u56 Z2897 56),Z4562⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4889 u50 50) u76 76) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z6126,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2079 u120 120),Z3430⟩,⟨⟨(R u7 Z316 7),(R (R Z5080 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6733,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u126 Z2388 126),Z3708⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5361 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z6888,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,Z2655,Z4064⟩,⟨⟨(R u7 Z710 7),(R (R Z5666 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1845 98),Z7294,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u57 Z3020 57),(R (R Z4734 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u22 22),Z6378,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R (R (R Z2157 u34 34) u46 46) u58 58),Z3471⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z6768,Z1341,Z1341⟩,(R u127 Z2435 127),Z3762⟩,⟨⟨Z551,(R (R Z5448 u50 50) u114 114),Z551,Z551⟩,⟨Z1651,Z6932,Z1651,Z1651⟩,Z2686,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨Z761,(R Z5736 u38 38),Z761,Z761⟩,⟨Z1903,(R Z7451 u28 28),Z1903,Z1903⟩,(R u126 Z3206 126),(R (R Z4756 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4809 u53 53) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R Z5828 u53 53),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1987 7),Z7586,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3335⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6518 u108 108),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2257,Z3579⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6811,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2495,(R Z3903 u84 84)⟩,⟨⟨Z646,(R (R Z5526 u50 50) u114 114),Z646,Z646⟩,⟨(R u98 Z1760 98),Z7069,(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2864,Z4392⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4860 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6022,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7752 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382⟩,⟨⟨Z293,(R Z5038 u53 53),Z293,Z293⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6686,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2334,Z3647⟩,⟨⟨Z436,(R Z5335 u90 90),Z436,Z436⟩,⟨(R u95 Z1580 95),(R Z6846 u28 28),(R u95 Z1580 95),(R u95 Z1580 95)⟩,Z2620,(R Z4018 u76 76)⟩,⟨⟨Z690,(R Z5613 u53 53),Z690,Z690⟩,⟨Z1814,(R Z7198 u108 108),Z1814,Z1814⟩,(R u57 Z2945 57),Z4624⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4907 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z6162,Z969,Z969⟩,Z2083,Z3439⟩,⟨⟨(R u71 Z320 71),(R Z5095 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z6738 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2394 126),Z3725⟩,⟨⟨Z499,(R (R (R Z5376 u50 50) u90 90) u114 114),Z499,Z499⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6894,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R Z2663 u123 123),Z4092⟩,⟨⟨(R u7 Z723 7),Z5685,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1854,Z7309,Z1854,Z1854⟩,(R (R Z3092 u58 58) u64 64),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z6398,Z1054,Z1054⟩,(R u98 Z2171 98),Z3500⟩,⟨⟨(R u7 Z337 7),(R Z5170 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1368 95),(R Z6783 u28 28),(R u95 Z1368 95),(R u95 Z1368 95)⟩,(R u127 Z2441 127),Z3820⟩,⟨⟨Z559,(R (R Z5467 u50 50) u114 114),Z559,Z559⟩,⟨(R u1 Z1672 1),(R Z6961 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨Z777,Z5761,Z777,Z777⟩,⟨Z1919,Z7481,Z1919,Z1919⟩,(R u127 (R u95 Z3246 95) 127),(R (R (R Z4764 u53 53) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4816 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5954,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R (R Z7593 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6550 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2261,Z3595⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6815,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2503 u108 108),(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z652,Z5549,Z652,Z652⟩,⟨(R (R u98 Z1764 98) u114 114),Z7082,(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,(R u127 Z2869 127),Z4462⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4866 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z6058,Z917,Z917⟩,⟨(R Z2052 u38 38),(R Z7768 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3388⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,Z6715,Z1187,Z1187⟩,(R Z2345 u125 125),Z3663⟩,⟨⟨Z456,(R Z5342 u90 90),Z456,Z456⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z6870 u108 108),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,Z2640,(R (R (R Z4026 u50 50) u76 76) u114 114)⟩,⟨⟨Z699,(R Z5634 u53 53),Z699,Z699⟩,⟨Z1825,(R Z7211 u108 108),Z1825,Z1825⟩,(R u121 Z2952 121),(R Z4634 u53 53)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4914 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z976,Z6286,Z976,Z976⟩,(R u121 Z2117 121),Z3446⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z6751,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2424 u43 43) u63 63),Z3739⟩,⟨⟨(R Z518 u43 43),(R Z5395 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u95 Z1635 95),Z6898,(R u95 Z1635 95),(R u95 Z1635 95)⟩,(R u56 Z2671 56),(R Z4142 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5693 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1863,Z7398,Z1863,Z1863⟩,(R (R Z3118 u108 108) u123 123),(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4955 u38 38),Z162,Z162⟩,⟨Z1072,Z6422,Z1072,Z1072⟩,(R u107 Z2228 107),Z3506⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1373 95),(R Z6789 u108 108),(R u95 Z1373 95),(R u95 Z1373 95)⟩,Z2459,Z3833⟩,⟨⟨(R Z572 u28 28),Z5483,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7038,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2761,(R (R (R Z4232 u22 22) u50 50) u114 114)⟩,⟨⟨Z787,(R Z5770 u53 53),Z787,Z787⟩,⟨(R u98 Z1951 98),Z7496,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u127 (R u126 Z3291 126) 127),(R (R (R (R Z4778 u22 22) u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4834 u53 53) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5978,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z7614 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5013,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1148 7),(R Z6638 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2267 u43 43),Z3616⟩,⟨⟨(R u65 Z418 65),(R Z5315 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1487 95),Z6832,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u121 Z2544 121),(R Z3992 u76 76)⟩,⟨⟨Z663,Z5570,Z663,Z663⟩,⟨(R Z1789 u43 43),(R Z7103 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u56 Z2888 56),Z4487⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4881 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z6082,Z935,Z935⟩,⟨Z2071,(R Z7844 u108 108),Z2071,Z2071⟩,Z3424⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1200 56),Z6720,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u126 Z2380 126),Z3690⟩,⟨⟨Z484,(R Z5350 u90 90),Z484,Z484⟩,⟨(R u95 Z1591 95),Z6884,(R u95 Z1591 95),(R u95 Z1591 95)⟩,Z2646,(R Z4042 u76 76)⟩,⟨⟨Z703,(R Z5648 u53 53),Z703,Z703⟩,⟨Z1835,(R Z7244 u108 108),Z1835,Z1835⟩,(R u121 Z2963 121),(R (R Z4676 u50 50) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4931 u22 22) u50 50) u114 114),Z88,Z88⟩,⟨Z983,Z6342,Z983,Z983⟩,(R u121 (R u107 Z2125 107) 121),Z3456⟩,⟨⟨(R u71 Z329 71),(R (R Z5134 u53 53) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),Z6762,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u107 Z2428 107),Z3756⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1642 95),Z6919,(R u95 Z1642 95),(R u95 Z1642 95)⟩,Z2675,(R Z4162 u84 84)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7412,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u126 Z3200 126),(R (R Z4747 u53 53) u76 76)⟩⟩,⟨⟨⟨Z166,Z4967,Z166,Z166⟩,⟨Z1105,Z6442,Z1105,Z1105⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3547⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z6796 u28 28),Z1381,Z1381⟩,(R (R Z2475 u46 46) u64 64),Z3860⟩,⟨⟨Z620,Z5489,Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z7043 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2769 u118 118) u125 125),(R Z4276 u90 90)⟩,⟨⟨Z799,(R (R Z5777 u50 50) u114 114),Z799,Z799⟩,⟨(R u98 Z1961 98),Z7516,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u126 Z3303 126),(R (R Z4786 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4793 u50 50) u76 76) u90 90) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R (R Z5823 u50 50) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1981 7),(R Z7578 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3322⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4973 u50 50) u114 114),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u118 118),Z6506,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2254,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z5245 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6804,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2484,Z3868⟩,⟨⟨Z631,Z5514,Z631,Z631⟩,⟨(R u98 Z1753 98),(R Z7058 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R Z2851 u53 53) u63 63),Z4344⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4847 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z6006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R Z7695 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3376⟩,⟨⟨Z289,(R (R Z5030 u50 50) u114 114),Z289,Z289⟩,⟨(R u71 Z1167 71),Z6666,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2323,Z3642⟩,⟨⟨(R u65 Z428 65),(R Z5332 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R Z6841 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2556 u114 114),(R (R Z4008 u38 38) u76 76)⟩,⟨⟨Z683,(R (R (R Z5602 u38 38) u50 50) u114 114),Z683,Z683⟩,⟨(R u107 Z1799 107),(R Z7167 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R u56 Z2903 56) u64 64),(R (R Z4566 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z6130 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2080 u120 120),Z3433⟩,⟨⟨(R u7 Z317 7),(R (R Z5081 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6734,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u126 Z2390 126),Z3710⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6889,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,Z2658,Z4068⟩,⟨⟨(R u7 Z714 7),Z5670,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1847 98),(R Z7297 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u57 Z3022 57),(R (R Z4735 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6382,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R (R Z2159 u46 46) u58 58),Z3472⟩,⟨⟨Z334,(R Z5165 u84 84),Z334,Z334⟩,⟨(R (R Z1363 u28 28) u31 31),Z6779,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u107 Z2438 107),Z3763⟩,⟨⟨Z553,(R Z5450 u53 53),Z553,Z553⟩,⟨Z1652,Z6933,Z1652,Z1652⟩,Z2700,(R Z4196 u22 22)⟩,⟨⟨Z770,(R (R (R Z5738 u38 38) u50 50) u114 114),Z770,Z770⟩,⟨Z1905,Z7469,Z1905,Z1905⟩,(R u126 Z3209 126),(R (R Z4758 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4813 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5841 u50 50) u114 114),Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z7590 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3337⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4985 u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z6526,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2258,Z3589⟩,⟨⟨(R u71 Z370 71),(R Z5270 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,Z6812,Z1447,Z1447⟩,Z2500,(R Z3974 u76 76)⟩,⟨⟨Z647,(R (R (R Z5536 u38 38) u50 50) u114 114),Z647,Z647⟩,⟨(R (R u98 Z1761 98) u114 114),Z7071,(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,(R u127 Z2865 127),Z4396⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4861 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6026,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2030,(R Z7753 u28 28),Z2030,Z2030⟩,Z3384⟩,⟨⟨Z294,(R (R (R Z5043 u50 50) u53 53) u114 114),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z6694 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2336,Z3649⟩,⟨⟨Z440,(R (R Z5336 u53 53) u90 90),Z440,Z440⟩,⟨(R u95 Z1581 95),Z6864,(R u95 Z1581 95),(R u95 Z1581 95)⟩,Z2623,(R Z4020 u76 76)⟩,⟨⟨Z692,Z5625,Z692,Z692⟩,⟨Z1818,Z7200,Z1818,Z1818⟩,(R u57 Z2947 57),(R (R Z4628 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4908 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,Z6166,Z971,Z971⟩,(R u57 Z2089 57),Z3441⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5096 u50 50) u84 84) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z6744 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2396,Z3729⟩,⟨⟨Z514,(R Z5380 u90 90),Z514,Z514⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6895,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R Z2664 u123 123),(R (R Z4100 u50 50) u114 114)⟩,⟨⟨(R u71 Z733 71),(R (R Z5687 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1856 98),(R Z7316 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4945 u90 90),Z141,Z141⟩,⟨Z1056,Z6402,Z1056,Z1056⟩,(R u98 Z2180 98),Z3501⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5172 u50 50) u84 84) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z6786,Z1369,Z1369⟩,(R u127 (R u107 Z2444 107) 127),Z3823⟩,⟨⟨Z561,(R Z5469 u53 53),Z561,Z561⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6967 u108 108),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4216 u22 22)⟩,⟨⟨Z779,(R (R Z5762 u50 50) u114 114),Z779,Z779⟩,⟨Z1920,(R Z7484 u108 108),Z1920,Z1920⟩,(R u127 (R u95 Z3247 95) 127),(R (R Z4766 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4820 u50 50) u76 76) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z7594 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4996 u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6562 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2262,Z3613⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1475 95),Z6816,(R u95 Z1475 95),(R u95 Z1475 95)⟩,Z2504,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z653,Z5559,Z653,Z653⟩,⟨Z1765,Z7084,Z1765,Z1765⟩,(R Z2874 u120 120),Z4474⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4876 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R Z6062 u28 28),Z922,Z922⟩,⟨Z2058,(R Z7823 u108 108),Z2058,Z2058⟩,Z3390⟩,⟨⟨(R u7 Z305 7),(R (R Z5063 u22 22) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1189 56),Z6716,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R Z2346 u125 125),Z3665⟩,⟨⟨Z459,(R Z5344 u90 90),Z459,Z459⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z6874 u108 108),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,Z2642,(R (R (R Z4028 u50 50) u76 76) u114 114)⟩,⟨⟨Z700,Z5636,Z700,Z700⟩,⟨Z1826,Z7216,Z1826,Z1826⟩,(R u121 Z2953 121),(R Z4636 u53 53)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,Z6306,Z977,Z977⟩,(R u121 Z2119 121),Z3449⟩,⟨⟨(R u71 Z326 71),(R Z5120 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z6753,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2425 u63 63),Z3750⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5397 u50 50) u90 90) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u95 Z1637 95),Z6899,(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R u56 Z2672 56),(R Z4144 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5694 u50 50) u53 53) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1869 u108 108),Z7400,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z3120 u108 108) u123 123),(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z163,Z4958,Z163,Z163⟩,⟨Z1075,Z6426,Z1075,Z1075⟩,(R u107 Z2230 107),Z3517⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5181 u50 50) u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z6791,Z1375,Z1375⟩,Z2461,Z3854⟩,⟨⟨Z599,(R Z5484 u53 53),Z599,Z599⟩,⟨(R u65 Z1698 65),Z7039,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2764,(R Z4248 u22 22)⟩,⟨⟨Z788,Z5772,Z788,Z788⟩,⟨Z1952,(R Z7497 u108 108),Z1952,Z1952⟩,(R u127 (R u126 Z3293 126) 127),(R (R (R Z4780 u22 22) u53 53) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4839 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z7619 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5015 u50 50) u114 114),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u71 Z1158 71),Z6646,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2295,Z3617⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5321 u50 50) u90 90) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),Z6833,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2547 121),(R Z3994 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5573 u50 50) u53 53) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z7124 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 (R u54 Z2890 54) 56),(R (R Z4492 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4883 u50 50) u76 76) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z6094,Z938,Z938⟩,Z2074,Z3425⟩,⟨⟨(R u7 Z312 7),(R (R Z5074 u84 84) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u22 22),(R Z6727 u108 108),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R u126 Z2382 126),Z3691⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5353 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6885,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z2649,(R Z4052 u84 84)⟩,⟨⟨Z704,(R (R (R Z5657 u38 38) u50 50) u114 114),Z704,Z704⟩,⟨Z1836,(R (R Z7253 u28 28) u108 108),Z1836,Z1836⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z4680 u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4933 u22 22) u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z6350,Z986,Z986⟩,(R u121 Z2126 121),Z3458⟩,⟨⟨(R u71 Z330 71),(R (R Z5141 u38 38) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6764,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u127 Z2430 127),Z3757⟩,⟨⟨Z547,(R (R Z5425 u50 50) u114 114),Z547,Z547⟩,⟨Z1644,(R Z6922 u28 28),Z1644,Z1644⟩,(R u56 Z2683 56),(R (R (R Z4166 u50 50) u84 84) u114 114)⟩,⟨⟨(R u71 Z749 71),(R Z5727 u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1897 u53 53),(R Z7413 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3202 126),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4968 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z6446,Z1108,Z1108⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3550⟩,⟨⟨(R u71 Z362 71),(R (R Z5218 u22 22) u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1384 95),Z6799,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R (R Z2477 u46 46) u64 64),Z3861⟩,⟨⟨Z621,(R (R Z5494 u50 50) u114 114),Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z7049 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4292 u50 50) u90 90) u114 114)⟩,⟨⟨Z800,(R (R Z5817 u50 50) u114 114),Z800,Z800⟩,⟨(R u98 Z1963 98),(R Z7518 u108 108),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u126 Z3306 126),(R (R Z4787 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4797 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R (R (R Z5824 u50 50) u53 53) u114 114),Z808,Z808⟩,⟨(R u7 Z1984 7),Z7583,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z6510,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2255,Z3570⟩,⟨⟨(R u71 Z367 71),(R Z5248 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6807,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2488,Z3875⟩,⟨⟨Z632,(R (R Z5515 u50 50) u114 114),Z632,Z632⟩,⟨(R u98 Z1756 98),(R Z7064 u108 108),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u127 Z2862 127),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4853 u38 38) u50 50) u76 76) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z6010,Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z7749 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3378⟩,⟨⟨Z290,Z5034,Z290,Z290⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6670,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2330,Z3644⟩,⟨⟨(R u65 Z430 65),(R Z5333 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R Z6843 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2613,(R Z4010 u76 76)⟩,⟨⟨Z684,Z5610,Z684,Z684⟩,⟨(R u107 Z1805 107),Z7189,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2940 57),(R (R Z4568 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4892 u50 50) u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z6142,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2081 u120 120),Z3434⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6735,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u126 Z2391 126),Z3713⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5374 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1600 95),Z6890,(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R Z2660 u123 123),Z4074⟩,⟨⟨(R u7 Z716 7),(R (R Z5681 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1848 98),(R Z7303 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u57 Z3033 57),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4941 u38 38) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z6386 u108 108),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3475⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6780,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u127 (R u107 Z2439 107) 127),Z3764⟩,⟨⟨Z555,(R (R (R Z5458 u38 38) u50 50) u114 114),Z555,Z555⟩,⟨Z1658,(R Z6936 u28 28),Z1658,Z1658⟩,(R (R Z2713 u114 114) u120 120),(R Z4200 u22 22)⟩,⟨⟨Z771,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z771,Z771⟩,⟨Z1911,(R Z7470 u108 108),Z1911,Z1911⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z4761 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4814 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z5855 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z7591 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3339⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z6530,Z1129,Z1129⟩,Z2259,Z3591⟩,⟨⟨Z386,(R (R (R Z5271 u22 22) u50 50) u114 114),Z386,Z386⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6813,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R Z2501 u108 108),(R Z3976 u76 76)⟩,⟨⟨Z649,Z5544,Z649,Z649⟩,⟨(R (R u98 Z1762 98) u114 114),(R Z7072 u28 28),(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,(R u127 Z2866 127),Z4430⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4862 u50 50) u76 76) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6030,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2038 56),(R (R Z7759 u28 28) u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3385⟩,⟨⟨Z295,(R (R Z5045 u50 50) u114 114),Z295,Z295⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6710,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R Z2342 u125 125),Z3651⟩,⟨⟨Z452,(R Z5338 u90 90),Z452,Z452⟩,⟨(R u95 Z1582 95),(R Z6865 u108 108),(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2632,(R Z4022 u76 76)⟩,⟨⟨Z693,(R (R Z5626 u50 50) u114 114),Z693,Z693⟩,⟨Z1823,Z7202,Z1823,Z1823⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4630⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4911 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z6194 u28 28),Z973,Z973⟩,(R u121 (R u107 Z2112 107) 121),Z3443⟩,⟨⟨(R u71 Z322 71),(R Z5105 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6749,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3733⟩,⟨⟨(R Z515 u43 43),(R Z5390 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6896,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2665 u123 123),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5689 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1857 98),(R Z7322 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4740 u38 38) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4946 u50 50) u90 90) u114 114),Z160,Z160⟩,⟨Z1058,Z6406,Z1058,Z1058⟩,(R Z2185 u108 108),Z3503⟩,⟨⟨(R u7 Z339 7),(R Z5173 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,Z6787,Z1370,Z1370⟩,(R u127 (R u107 Z2446 107) 127),Z3824⟩,⟨⟨Z564,Z5481,Z564,Z564⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6999 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2757,(R Z4224 u22 22)⟩,⟨⟨Z780,Z5766,Z780,Z780⟩,⟨Z1922,Z7490,Z1922,Z1922⟩,(R u127 (R u95 Z3257 95) 127),(R (R Z4772 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4828 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5970,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z7595 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R Z268 u22 22),Z5000,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1141 7),Z6630,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2264 u43 43),Z3614⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1484 95),Z6818,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R Z2505 u108 108),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z654,(R (R Z5560 u50 50) u114 114),Z654,Z654⟩,⟨(R Z1787 u43 43),Z7096,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u56 Z2884 56),Z4485⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4877 u50 50) u76 76) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,Z6074,Z924,Z924⟩,⟨Z2061,Z7825,Z2061,Z2061⟩,Z3413⟩,⟨⟨(R u7 Z306 7),(R (R Z5065 u22 22) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1191 56),Z6717,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R Z2347 u125 125),Z3670⟩,⟨⟨Z461,(R Z5345 u90 90),Z461,Z461⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6876,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,Z2643,(R Z4030 u76 76)⟩,⟨⟨Z701,(R (R (R Z5639 u50 50) u53 53) u114 114),Z701,Z701⟩,⟨Z1827,(R Z7217 u28 28),Z1827,Z1827⟩,(R u121 Z2961 121),(R (R Z4650 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4917 u53 53) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R Z6310 u28 28),Z980,Z980⟩,(R u121 (R u107 Z2121 107) 121),Z3452⟩,⟨⟨(R u71 Z327 71),(R Z5131 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z6754 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2426 u43 43) u63 63),Z3752⟩,⟨⟨(R u107 Z535 107),(R Z5401 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1638 95),Z6900,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R u56 Z2673 56),(R Z4150 u84 84)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5696 u50 50) u114 114),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1871,Z7406,Z1871,Z1871⟩,(R (R Z3121 u108 108) u123 123),(R (R (R Z4745 u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨Z164,(R (R Z4960 u50 50) u114 114),Z164,Z164⟩,⟨Z1103,Z6430,Z1103,Z1103⟩,(R u107 Z2233 107),Z3519⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1378 95),Z6793,(R u95 Z1378 95),(R u95 Z1378 95)⟩,Z2463,Z3858⟩,⟨⟨Z609,Z5486,Z609,Z609⟩,⟨(R u65 Z1700 65),Z7040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2766 u118 118) u125 125),(R Z4256 u90 90)⟩,⟨⟨Z794,(R (R Z5774 u50 50) u114 114),Z794,Z794⟩,⟨(R u98 Z1955 98),Z7499,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u127 (R u126 Z3294 126) 127),(R (R Z4782 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4842 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z7623 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨Z285,(R Z5017 u53 53),Z285,Z285⟩,⟨(R u71 Z1161 71),Z6650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2310,Z3618⟩,⟨⟨(R u65 Z422 65),(R Z5327 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R Z6835 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2548 121),(R Z3996 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5575 u50 50) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1791 u43 43),(R (R Z7133 u28 28) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 (R u54 Z2891 54) 56),(R Z4516 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4885 u53 53) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z6114,Z940,Z940⟩,(R Z2077 u120 120),Z3427⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,Z6731,Z1210,Z1210⟩,(R u126 Z2384 126),Z3692⟩,⟨⟨(R Z488 u76 76),(R Z5356 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6886,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,Z2651,(R Z4056 u22 22)⟩,⟨⟨Z705,(R Z5661 u38 38),Z705,Z705⟩,⟨Z1837,(R Z7288 u108 108),Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4688 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4935 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z6358,Z989,Z989⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6765,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u107 Z2432 107),Z3759⟩,⟨⟨Z548,Z5435,Z548,Z548⟩,⟨Z1646,Z6926,Z1646,Z1646⟩,(R u56 Z2684 56),(R (R (R Z4168 u50 50) u84 84) u114 114)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5728 u38 38) u53 53),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1899,(R Z7419 u108 108),Z1899,Z1899⟩,(R u126 Z3203 126),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4969,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1113,Z6450,Z1113,Z1113⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3563⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1391 u123 123),Z6800,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2478 u46 46) u64 64),Z3863⟩,⟨⟨Z625,(R (R (R Z5495 u50 50) u53 53) u114 114),Z625,Z625⟩,⟨(R u98 Z1740 98),Z7053,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R Z2771 u125 125),Z4316⟩,⟨⟨Z804,Z5818,Z804,Z804⟩,⟨(R u98 Z1968 98),Z7520,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3318,(R (R Z4789 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4807 u50 50) u76 76) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R (R Z5826 u50 50) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1986 7),(R Z7584 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3333⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4981,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z6514,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2256,Z3572⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6808 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2489,Z3881⟩,⟨⟨Z635,Z5519,Z635,Z635⟩,⟨(R (R u98 Z1759 98) u114 114),Z7068,(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,Z2863,Z4384⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4855 u38 38) u53 53) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z6014 u108 108),Z864,Z864⟩,⟨(R u71 Z2022 71),(R (R Z7750 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3380⟩,⟨⟨Z292,(R (R Z5036 u50 50) u114 114),Z292,Z292⟩,⟨(R u71 Z1171 71),Z6682,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2332,Z3645⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1547 u90 90),(R (R Z6844 u28 28) u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2619,(R Z4012 u76 76)⟩,⟨⟨Z689,(R (R Z5611 u50 50) u114 114),Z689,Z689⟩,⟨(R u107 Z1808 107),(R Z7192 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2941 57),(R Z4576 u53 53)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4905 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z6150,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2082 u120 120),Z3437⟩,⟨⟨(R u71 Z319 71),(R (R Z5086 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6737,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u126 Z2393 126),Z3715⟩,⟨⟨Z493,(R Z5375 u90 90),Z493,Z493⟩,⟨Z1606,(R Z6891 u28 28),Z1606,Z1606⟩,(R Z2661 u123 123),Z4084⟩,⟨⟨(R u7 Z720 7),Z5682,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1850,Z7307,Z1850,Z1850⟩,Z3071,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z6394,Z1053,Z1053⟩,(R (R (R Z2162 u34 34) u46 46) u58 58),Z3498⟩,⟨⟨(R u7 Z336 7),(R Z5167 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z6782,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u107 Z2440 107),Z3784⟩,⟨⟨Z557,(R (R Z5460 u38 38) u53 53),Z557,Z557⟩,⟨Z1659,(R Z6942 u108 108),Z1659,Z1659⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4208 u22 22)⟩,⟨⟨Z774,(R (R (R Z5741 u38 38) u50 50) u114 114),Z774,Z774⟩,⟨Z1914,(R Z7479 u108 108),Z1914,Z1914⟩,(R u127 Z3245 127),(R (R (R (R Z4762 u50 50) u76 76) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4815 u38 38) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z7592 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4989,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z6542 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2260,Z3593⟩,⟨⟨Z387,(R Z5275 u22 22),Z387,Z387⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6814 u108 108),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2502 u108 108),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z651,(R (R Z5545 u50 50) u114 114),Z651,Z651⟩,⟨(R (R u98 Z1763 98) u114 114),(R Z7078 u108 108),(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,(R u127 Z2868 127),Z4438⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4864 u53 53) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6046,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2047 56),(R Z7761 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3386⟩,⟨⟨Z296,(R (R (R Z5057 u22 22) u84 84) u90 90),Z296,Z296⟩,⟨Z1182,Z6713,Z1182,Z1182⟩,(R Z2344 u125 125),Z3661⟩,⟨⟨Z453,(R Z5340 u90 90),Z453,Z453⟩,⟨(R u127 (R u95 Z1583 95) 127),Z6867,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,Z2637,(R Z4023 u76 76)⟩,⟨⟨Z695,Z5630,Z695,Z695⟩,⟨Z1824,Z7204,Z1824,Z1824⟩,(R u121 Z2951 121),Z4632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4913 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,Z6226,Z974,Z974⟩,(R u121 Z2115 121),Z3445⟩,⟨⟨(R u71 Z324 71),(R Z5107 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z6750,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2423 u43 43),Z3735⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5391 u50 50) u90 90) u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u95 Z1633 95),(R Z6897 u108 108),(R u95 Z1633 95),(R u95 Z1633 95)⟩,Z2666,(R Z4138 u84 84)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5691,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u98 Z1860 98),(R (R Z7358 u28 28) u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4950 u90 90),Z161,Z161⟩,⟨Z1070,(R Z6410 u28 28),Z1070,Z1070⟩,(R u107 Z2226 107),Z3505⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1372 95),Z6788,(R u95 Z1372 95),(R u95 Z1372 95)⟩,Z2454,Z3829⟩,⟨⟨(R Z569 u28 28),(R (R Z5482 u50 50) u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7037,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2758,(R Z4228 u22 22)⟩,⟨⟨Z783,(R (R Z5768 u50 50) u114 114),Z783,Z783⟩,⟨Z1923,(R Z7491 u28 28),Z1923,Z1923⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z4774 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4832 u50 50) u76 76) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z7596 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5006 u38 38) u50 50) u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),Z6634,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2266 u43 43),Z3615⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1485 95),(R Z6829 u28 28),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R Z2506 u108 108),(R Z3990 u76 76)⟩,⟨⟨Z657,(R (R Z5566 u50 50) u114 114),Z657,Z657⟩,⟨Z1788,(R Z7097 u28 28),Z1788,Z1788⟩,(R u56 Z2885 56),Z4486⟩⟩,⟨⟨⟨Z35,(R Z4878 u76 76),Z35,Z35⟩,⟨Z926,Z6078,Z926,Z926⟩,⟨Z2067,(R Z7828 u108 108),Z2067,Z2067⟩,Z3422⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1199,Z6718,Z1199,Z1199⟩,(R u126 Z2377 126),Z3689⟩,⟨⟨Z473,(R (R (R Z5346 u50 50) u90 90) u114 114),Z473,Z473⟩,⟨(R u95 Z1590 95),(R Z6879 u108 108),(R u95 Z1590 95),(R u95 Z1590 95)⟩,Z2645,(R (R Z4036 u53 53) u76 76)⟩,⟨⟨Z702,(R (R Z5641 u50 50) u114 114),Z702,Z702⟩,⟨Z1828,(R Z7223 u108 108),Z1828,Z1828⟩,(R u121 Z2962 121),(R (R Z4675 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4919 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z982,Z6326,Z982,Z982⟩,(R u121 (R u107 Z2123 107) 121),Z3454⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z6760 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2427 u43 43) u63 63),Z3754⟩,⟨⟨(R u107 Z538 107),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1640 95),Z6918,(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z2674,(R Z4152 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7407 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R Z3123 u108 108),(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z165,Z4966,Z165,Z165⟩,⟨Z1104,(R Z6434 u108 108),Z1104,Z1104⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3524⟩,⟨⟨(R u7 Z344 7),(R (R Z5206 u22 22) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1379 95),Z6795,(R u95 Z1379 95),(R u95 Z1379 95)⟩,Z2472,Z3859⟩,⟨⟨Z615,(R (R Z5488 u50 50) u114 114),Z615,Z615⟩,⟨(R u65 Z1701 65),Z7042,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2767 u118 118) u125 125),(R Z4260 u90 90)⟩,⟨⟨Z798,(R (R (R Z5775 u50 50) u53 53) u114 114),Z798,Z798⟩,⟨(R u98 Z1957 98),(R Z7512 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 Z3302 126),(R (R Z4785 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4843 u50 50) u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5990 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R Z7650 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨Z287,Z5019,Z287,Z287⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6654,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R (R Z2318 u46 46) u61 61),Z3619⟩,⟨⟨(R u65 Z424 65),(R Z5328 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),Z6837,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2550 121),(R Z4002 u76 76)⟩,⟨⟨Z679,(R (R Z5592 u50 50) u114 114),Z679,Z679⟩,⟨(R u107 Z1793 107),(R Z7163 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4530 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4887 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z6118,Z943,Z943⟩,Z2078,Z3428⟩,⟨⟨(R u7 Z315 7),(R (R Z5078 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z6732,Z1222,Z1222⟩,(R u126 Z2386 126),Z3696⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5357 u50 50) u90 90) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6887,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,Z2652,(R Z4060 u90 90)⟩,⟨⟨(R u7 Z707 7),Z5665,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,Z7293,Z1838,Z1838⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4938 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z6374,Z1023,Z1023⟩,Z2136,Z3470⟩,⟨⟨(R u71 Z332 71),(R Z5149 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6766,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u127 (R u107 Z2433 107) 127),Z3760⟩,⟨⟨Z550,Z5447,Z550,Z550⟩,⟨Z1649,(R Z6928 u108 108),Z1649,Z1649⟩,(R u56 Z2685 56),(R (R Z4176 u53 53) u84 84)⟩,⟨⟨Z758,(R (R (R Z5732 u38 38) u50 50) u114 114),Z758,Z758⟩,⟨Z1900,(R (R Z7449 u28 28) u108 108),Z1900,Z1900⟩,(R u126 Z3205 126),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4971,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,Z6486,Z1114,Z1114⟩,(R (R u107 Z2241 107) u123 123),Z3564⟩,⟨⟨(R u71 Z364 71),(R Z5237 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,Z6801,Z1427,Z1427⟩,(R (R Z2480 u46 46) u64 64),Z3864⟩,⟨⟨Z628,(R (R Z5497 u50 50) u114 114),Z628,Z628⟩,⟨(R u98 Z1743 98),Z7054,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2825,Z4332⟩,⟨⟨(R Z805 u76 76),(R Z5819 u53 53),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1974 u118 118),(R Z7529 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3319,(R (R Z4791 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25028 ok25028)
