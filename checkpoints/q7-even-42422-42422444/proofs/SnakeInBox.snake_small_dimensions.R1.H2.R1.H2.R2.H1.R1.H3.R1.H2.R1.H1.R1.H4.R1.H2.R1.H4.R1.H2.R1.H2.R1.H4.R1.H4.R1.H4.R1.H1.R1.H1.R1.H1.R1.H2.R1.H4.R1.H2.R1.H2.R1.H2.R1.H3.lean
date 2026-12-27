import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s30739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1144039658134208552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 9150539935839179931724) (lf 14698537163) (lf 14698537163)) (lf 1876169)) (node (node (lf 1663115) (lf 1008900880973791243) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8486511174787770613804) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 1103466581033435156) (lf 14027432081) (lf 14027432081)) (lf 991349)) (node (node (lf 46732801122323) (lf 1026904284635398168) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900403601361141784) (lf 1103503967650562116) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 2105569)) (node (node (lf 1220749) (lf 954857684640038952) (lf 1220749) (lf 1220749)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 999900282413105174) (lf 140202699612367) (lf 140202699612367)) (lf 3326251))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 126456052433063) (lf 7379517379178834346028) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939107644646129676) (lf 8486484175180238897236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1648378493358686254)) (node (node (lf 253963) (lf 12214255627) (lf 253963) (lf 253963)) (node (lf 26941189365801) (lf 14227767348) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1103500666028621846) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 10256524826167014998022) (lf 1026904284635496472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732417495893667069982) (lf 7822338321638029361206) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930329) (lf 7969786148149640167432) (lf 136904298930329) (lf 136904298930329)) (lf 3260681)) (node (node (lf 1302679) (lf 126450682724392) (lf 1302679) (lf 1302679)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821465) (lf 828759099599880230) (lf 17248821465) (lf 17248821465)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 139649520484396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (lf 1958097)) (node (node (lf 1140957193) (lf 15436177510) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 101166210785318) (lf 121510330671253) (lf 121510330671253)) (lf 1007707)) (node (node (lf 1261056275853262856) (lf 8265006119719660945432) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 21475369008) (lf 9371954895824997842998) (lf 21475369008) (lf 21475369008)) (node (lf 6241869909) (lf 828743704692031500) (lf 6241869909) (lf 6241869909)) (lf 3195157)) (node (node (lf 1843345) (lf 16643981352) (lf 1843345) (lf 1843345)) (node (lf 1477229061658452036) (lf 9371900858127027437632) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1859747) (lf 972881985465417790) (lf 1859747) (lf 1859747)) (lf 3490121))) (node (node (node (lf 79791760533807327459983364) (lf 3489988619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1103486371437723656) (lf 44535523156041) (lf 44535523156041)) (lf 811091)) (node (node (lf 1204243) (lf 1144026464867303500) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1144030862041055284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 1103500667773452336) (lf 1826967) (lf 1826967)) (lf 14093884496544902398014)) (node (node (lf 7969822186296669536392) (lf 9371900836136794882072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13624713411) (lf 125357748158536) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034767) (lf 6125057704176870785044) (lf 53332690034767) (lf 53332690034767)) (lf 3293467)) (node (node (lf 12013887651) (lf 1008918473160097832) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 8486457146985404858440) (lf 119310502109321) (lf 119310502109321)) (lf 1892579) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 864785690750517292) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 8486484170782192386124) (lf 44535388921925) (lf 44535388921925)) (lf 16040878251)) (node (node (lf 81000834017446539126980612) (lf 1144008871808172043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 9371972904725949218860) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 134702523645972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2040053)) (node (node (lf 10182981059645284720644) (lf 7527046284777389129752) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105565532897432) (lf 139650191573046) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368537) (lf 1103503968992739416) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 1810573) (lf 1035922479140667432) (lf 1810573) (lf 1810573)) (node (lf 117111478853827) (lf 139652607492186) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 828753601907441700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522861))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8412535047308448284716) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (lf 2089199)) (node (node (lf 1187979) (lf 13422911560) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 15435874356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995624981) (lf 1103492969715548186) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943)) (node (node (lf 100615582834835) (lf 8412535036313332006936) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200686117023) (lf 9150503894947532996662) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961290) (lf 972878683709308936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 12819095707) (lf 918834384642424872) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 7822338327135587500096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 3309887))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 8043645201829859950636) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (lf 2105553)) (node (node (lf 5435957257) (lf 17046790270) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 954875276826345524) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1103492970520854566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711434936395595868)) (node (node (lf 101715094462613) (lf 8265042148516679974936) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575601) (lf 109964048269376) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 7674512144379207122956) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 8412724209487914467392) (lf 14564270277) (lf 14564270277)) (node (lf 13134604257418382426148) (lf 999906881764573252) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293515))) (node (node (node (lf 83572548509828) (lf 119856096297000) (lf 83572548509828) (lf 83572548509828)) (node (lf 846773498580123812) (lf 9371864818334892130348) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 1103503963624030216) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023669)) (node (node (lf 1812127763) (lf 1144030862041055239) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1026943867054456884) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 134703329247300) (lf 1777753) (lf 1777753)) (lf 1153061708850118878)) (node (node (lf 10671579283) (lf 8486511163792654336024) (lf 10671579283) (lf 10671579283)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 12913153249393756454942) (lf 855785094202769428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 55528088969251) (lf 1008922871206674472) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027399305) (lf 9150566955237920948296) (lf 14027399305) (lf 14027399305)) (lf 2023655) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 981879282806980652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 9150593979034708475980) (lf 59928551710733) (lf 59928551710733)) (lf 15973761194)) (node (node (lf 112711552868493) (lf 105557411659787) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1103503964429336596) (lf 1745107) (lf 1745107)) (lf 8121147495)) (node (node (lf 10268876933) (lf 8412490000317058220056) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 9371810780636921724982) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711885001) (lf 828743704423596040) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 1302559) (lf 426024) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 139653010145376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 7674638258362913259556) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 109962706092076) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301325) (lf 9371972926716181774420) (lf 121510062301325) (lf 121510062301325)) (lf 16040911023)) (node (node (lf 1302667) (lf 14227767307) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 918839882200645684) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 101166076616740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 206716307161204)) (node (node (lf 12282159251) (lf 116558433779736) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656622) (lf 8412670160794827784246) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610245066955) (lf 8191327221019652587528) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 1892547) (lf 8486421113790339317824) (lf 1892547) (lf 1892547)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292772) (lf 9150449846254446313516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 134703328747588) (lf 16040730831) (lf 16040730831)) (lf 140753461969072)) (node (node (lf 11879456909) (lf 954873077803057163) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1035940071326974004) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827033) (lf 134702523826218) (lf 1827033) (lf 1827033)) (lf 2007261)) (node (node (lf 119309428007063) (lf 7822338305145354944536) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526449) (lf 123158187999296) (lf 12953526449) (lf 12953526449)) (node (lf 1810651) (lf 7453178237092054122508) (lf 1810651) (lf 1810651)) (lf 3293463)) (node (node (lf 3422871587) (lf 918844280247222312) (lf 3422871587) (lf 3422871587)) (node (lf 1712329) (lf 9371972915721065496640) (lf 1712329) (lf 1712329)) (node (lf 15369789637) (lf 999913478834339920) (lf 15369789637) (lf 15369789637)) (lf 3178833))) (node (node (node (lf 109961364504713) (lf 139646432772107) (lf 109961364504713) (lf 109961364504713)) (node (lf 846773498580074636) (lf 8486457131592242069548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858317001) (lf 1103472078054785036) (lf 114912858317001) (lf 114912858317001)) (lf 2023651)) (node (node (lf 14161191059) (lf 1144039658134208519) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1117018059967332404) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 118759604838488) (lf 66526426865737) (lf 66526426865737)) (lf 1148553160883421374)) (node (node (lf 981871590588432522) (lf 9371981900930087698456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 999900282278887444) (lf 140202833862875) (lf 140202833862875)) (lf 3408169)) (node (node (lf 55528894341157) (lf 1008926169741606952) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 9371954905720602493000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911015) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1116987273641361452) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 9371981929517390020684) (lf 51132727140365) (lf 51132727140365)) (lf 7315693645)) (node (node (lf 13758734477) (lf 125351036878859) (lf 13758734477) (lf 13758734477)) (node (lf 16040452263) (lf 1144014369366392884) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 134702523662358) (lf 1794259) (lf 1794259)) (lf 7986798647)) (node (node (lf 954846693886673028) (lf 10200973336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548461) (lf 8265042165009354391606) (lf 1548461) (lf 1548461)) (node (lf 136904298930389) (lf 828753600028393480) (lf 136904298930389) (lf 136904298930389)) (lf 3383707)) (node (node (lf 4228112407) (lf 116553870114856) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 136354877866086) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821471) (lf 936849888569327652) (lf 17248821471) (lf 17248821471)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 1342097980609806346) (lf 123156845821996) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990904631520952460) (lf 9150593986731289870426) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040911055)) (node (node (lf 1695903) (lf 15033524320) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 1035933474257109044) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 1103500666968145956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249018073)) (node (node (lf 48929945346069) (lf 126454038577176) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019320927797406) (lf 8412697182392592056374) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 1253521) (lf 14630469672) (lf 1253521) (lf 1253521)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892579) (lf 972878686393663536) (lf 1892579) (lf 1892579)) (lf 3195205))) (node (node (node (lf 1122313) (lf 10200743947) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8043681230626878980140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 1103472077786349576) (lf 1827023) (lf 1827023)) (lf 974899)) (node (node (lf 14026940553) (lf 1117002668079775816) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 1008922871206674484) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777815) (lf 1103486374122078256) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 119307280490633) (lf 8486421091800106762264) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 936849886958714892) (lf 14832804045) (lf 14832804045)) (lf 3162395)) (node (node (lf 15235063971) (lf 1117002666804314152) (lf 15235063971) (lf 15235063971)) (node (lf 1646729) (lf 9150503904843137646664) (lf 1646729) (lf 1646729)) (node (lf 1612353545167495266) (lf 7969930296323065118788) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3342673))) (node (node (node (lf 614411) (lf 900814488306286603) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 1103500665357533196) (lf 123709085556937) (lf 123709085556937)) (lf 1859763)) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1103500668712976446) (lf 53332287234073) (lf 53332287234073)) (lf 17249067201)) (node (node (lf 1810587) (lf 11543085096) (lf 1810587) (lf 1810587)) (node (lf 55531042054213) (lf 125358553464916) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862815) (lf 855785094336987158) (lf 140202833862815) (lf 140202833862815)) (lf 3195179)) (node (node (lf 94569074278532) (lf 1117015860944044072) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 9372062992111659581512) (lf 13893214411) (lf 13893214411)) (lf 2040039) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1144050653250650152) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 9371900864724097204300) (lf 14698504387) (lf 14698504387)) (lf 2040009)) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 1103472078591655956) (lf 15101206729) (lf 15101206729)) (lf 958565)) (node (node (lf 46732801155093) (lf 774702702281457688) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184567) (lf 125356540198966) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 1103500669518282826) (lf 15101272277) (lf 15101272277)) (lf 2105537)) (node (node (lf 1548437) (lf 981879282806915112) (lf 1548437) (lf 1548437)) (node (lf 97926681115941660810297348) (lf 125358956118106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612319) (lf 828753601236353050) (lf 140202699612319) (lf 140202699612319)) (lf 3391789))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 7527091331768779194412) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (lf 1648386740299874350)) (node (node (lf 385055) (lf 12214951990) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 14630469684) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1103503964563554326) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 10256632912558071889926) (lf 1116976278525083672) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732696719070564040734) (lf 8265060179407863906358) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9150593986187708924056) (lf 855785093397463048) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3293449)) (node (node (lf 1564831) (lf 136347495333928) (lf 1564831) (lf 1564831)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821457) (lf 7969786164642314584102) (lf 17248821457) (lf 17248821457)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9371972933313251541088) (lf 7449747535) (lf 7449747535)) (lf 1958065)) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 1035937872303685684) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406084) (lf 134702523793446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007725)) (node (node (lf 1261056275853246472) (lf 8412580072309605793816) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575613) (lf 8486529194683838267446) (lf 12953575613) (lf 12953575613)) (node (lf 6241869901) (lf 7010429357724455305228) (lf 6241869901) (lf 6241869901)) (lf 3227925)) (node (node (lf 1843393) (lf 17046683688) (lf 1843393) (lf 1843393)) (node (lf 1477229061188648968) (lf 8265123235300205346880) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1876069) (lf 909834889216999492) (lf 1876069) (lf 1876069)) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 8265060173910305767468) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 1103489669972656136) (lf 53331750395977) (lf 53331750395977)) (lf 811059)) (node (node (lf 1543675923) (lf 981901273039798283) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1008926169741606964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716375) (lf 1103503966308384816) (lf 16577716375) (lf 16577716375)) (lf 141304358756543)) (node (node (lf 1269787) (lf 8412697165899917639704) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 126457259802696) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 828752501322055700) (lf 69825498701915) (lf 69825498701915)) (lf 3227941)) (node (node (lf 15235113123) (lf 1026932871938015272) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 9150539933640156676168) (lf 13490495625) (lf 13490495625)) (lf 15504007335) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 900814488306352172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 9150566957436944203852) (lf 59928820162635) (lf 59928820162635)) (lf 16040681643)) (node (node (lf 9887797121270329483274) (lf 1144008872681259052) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702695) (lf 9371981911925203976236) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103489670777962516) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 10268876947) (lf 7822194189957278826520) (lf 10268876947) (lf 10268876947)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 1103512765085892696) (lf 15101272265) (lf 15101272265)) (lf 3260675)) (node (node (lf 12684796045) (lf 1116987273641295912) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289283) (lf 125359358771296) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 7969741127546529169444) (lf 1843297) (lf 1843297)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 8486322023603420708908) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 9371954912317672259668) (lf 121509793849485) (lf 121509793849485)) (lf 1958095)) (node (node (lf 1302673) (lf 13690830855) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 16643981364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1103473179177041956) (lf 46734814781461) (lf 46734814781461)) (lf 2023607)) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833775) (lf 9371864823832450269238) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357895706) (lf 999900281473581064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 14966579355) (lf 981884780365135912) (lf 14966579355) (lf 14966579355)) (node (lf 1646787) (lf 8043699256020504772672) (lf 1646787) (lf 1646787)) (node (lf 6778806339) (lf 936849888703545382) (lf 6778806339) (lf 6778806339)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (lf 2105521)) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 100067571941522) (lf 981896874993221684) (lf 100067571941522) (lf 100067571941522)) (node (lf 9003002018649834291348) (lf 1103496269055787046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105589)) (node (node (lf 10268893321) (lf 8412616101106624823320) (lf 10268893321) (lf 10268893321)) (node (lf 17248559295) (lf 112163071557696) (lf 17248559295) (lf 17248559295)) (node (lf 15101305051) (lf 7969660049559096819724) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 2617548835) (lf 1008911876090232872) (lf 2617548835) (lf 2617548835)) (node (lf 1646789) (lf 8486511185782886891584) (lf 1646789) (lf 1646789)) (node (lf 13134604253569890156580) (lf 936859785516154954) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667))) (node (node (node (lf 900803498022609028) (lf 126450682626055) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 792728653582860428) (lf 8043735273822407524396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 1103512759717183496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007267)) (node (node (lf 10134659219) (lf 1144030862041055243) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1035951066443415604) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 134703731900490) (lf 53332287332425) (lf 53332287332425)) (lf 1153061708850118846)) (node (node (lf 14698143899) (lf 9150593950447406153752) (lf 14698143899) (lf 14698143899)) (node (lf 1859779) (lf 119860458373196) (lf 1859779) (lf 1859779)) (node (lf 12913288357932668928030) (lf 882806691967041556) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711)) (node (node (lf 29140078370853) (lf 1026937269984591912) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 8412724213885960978504) (lf 14564270217) (lf 14564270217)) (lf 1892519) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1008900880973856812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 9371954907919625748556) (lf 51132727140421) (lf 51132727140421)) (lf 15973564586)) (node (node (lf 11610988677) (lf 109955995041803) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 954863182198259764) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (lf 8121147447)) (node (node (lf 14295441557) (lf 8486276976612030644248) (lf 14295441557) (lf 14295441557)) (node (lf 136352328261784) (lf 7527172402059630149686) (lf 136352328261784) (lf 136352328261784)) (node (lf 14564270233) (lf 828744803935240200) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 2080595991) (lf 105557411659816) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 126459138850916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401323098192) (lf 7969786163542802956324) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 9371981933915436531796) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114718415)) (node (node (lf 1433739) (lf 14228217940) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 954868679756480564) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632852) (lf 1103489671851704356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988264583256)) (node (node (lf 819742003801809042) (lf 119856968712216) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1144019871287656606) (lf 8486457137089800208438) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245001371) (lf 8781623031379431981064) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 1302681) (lf 13422362664) (lf 1302681) (lf 1302681)) (node (lf 1892559) (lf 9150503900445091135552) (lf 1892559) (lf 1892559)) (node (lf 1876195) (lf 972878685991010346) (lf 1876195) (lf 1876195)) (lf 3522881))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 11068532859376786292748) (lf 9371810775139363586092) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695947) (lf 1103458883646619656) (lf 1695947) (lf 1695947)) (lf 1007735)) (node (node (lf 14026940557) (lf 954873081494143048) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 1117004865827602484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577716441) (lf 1103492970789290026) (lf 16577716441) (lf 16577716441)) (lf 2007229)) (node (node (lf 10268876937) (lf 8043699234030272217112) (lf 10268876937) (lf 10268876937)) (node (lf 17248559289) (lf 125357211287616) (lf 17248559289) (lf 17248559289)) (node (lf 15101305045) (lf 828753600296828940) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 9372062987713613070400) (lf 14027399305) (lf 14027399305)) (node (lf 15369543845) (lf 1071975470918910040) (lf 15369543845) (lf 15369543845)) (lf 3211601))) (node (node (node (lf 106507) (lf 94561490010123) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1103473177566429196) (lf 14027448525) (lf 14027448525)) (lf 2023635)) (node (node (lf 10403111059) (lf 1144039658134208523) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1144039658134208564) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 134705074077790) (lf 48933972287513) (lf 48933972287513)) (lf 17249067257)) (node (node (lf 1269909) (lf 9372062965723380514840) (lf 1269909) (lf 1269909)) (node (lf 55531042021443) (lf 139651667968076) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195679) (lf 7674755343157132083220) (lf 123710025195679) (lf 123710025195679)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 1026940568519524392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500821782538) (lf 9150611991234194735176) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1892581) (lf 3211615)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 100067236438178) (lf 1144008871808237612) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162573) (lf 9372062994310682837068) (lf 59928820162573) (lf 59928820162573)) (lf 7315693613)) (node (node (lf 7527046280383705464964) (lf 125353654517812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 12885426228) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1103489670912180246) (lf 1728707) (lf 1728707)) (lf 17114800375)) (node (node (lf 1237015) (lf 900803493190074392) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8412616117599299239990) (lf 1564735) (lf 1564735)) (node (lf 123709622493337) (lf 7969741112153366380552) (lf 123709622493337) (lf 123709622493337)) (lf 3178761)) (node (node (lf 6375596055) (lf 119852807651368) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 139653412798566) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305049) (lf 972878685588357156) (lf 15101305049) (lf 15101305049)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 125355869110316) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989720716) (lf 9371954915616207143002) (lf 990906280989720716) (lf 990906280989720716)) (lf 16040911023)) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 918844280247222324) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 1103503965503078436) (lf 117112149942421) (lf 117112149942421)) (lf 16711884985)) (node (node (lf 48929945346057) (lf 136349643374616) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455)) (node (node (lf 1581209) (lf 15033172008) (lf 1581209) (lf 1581209)) (node (lf 44535120437257) (lf 8412670166292385923136) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007363) (lf 7969876242132420296752) (lf 15504007363) (lf 15504007363)) (lf 3227973))) (node (node (node (lf 40134925950981) (lf 10201686040) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915728511147) (lf 8265042159511796252716) (lf 103915728511147) (lf 103915728511147)) (node (lf 1958095) (lf 1103473177297993736) (lf 1958095) (lf 1958095)) (lf 1007715)) (node (node (lf 1450129) (lf 1144024264971190283) (lf 1450129) (lf 1450129)) (node (lf 11437260579116744491030) (lf 1026937269984591924) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827027) (lf 1103489672657010736) (lf 1827027) (lf 1827027)) (lf 69826438225983)) (node (node (lf 12416393353) (lf 9150503878454858579992) (lf 12416393353) (lf 12416393353)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 972878683977744396) (lf 1810645) (lf 1810645)) (lf 3195163)) (node (node (lf 11476983971) (lf 1144024264971190312) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 9371864833728054919240) (lf 14027399365) (lf 14027399365)) (lf 13208400242012121219110) (lf 3375445))) (node (node (node (lf 1155211) (lf 918828891312324652) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 14027432137) (lf 1103503963892465676) (lf 14027432137) (lf 14027432137)) (lf 1728691)) (node (node (lf 14161240211) (lf 900803493189976088) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1103492972534120516) (lf 66526963769369) (lf 66526963769369)) (lf 2105593)) (node (node (lf 10403094669) (lf 864785690750451752) (lf 10403094669) (lf 10403094669)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 882806692101259286) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 125355869642914) (lf 1144037459110920232) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 8043735291414593568844) (lf 120410282221763) (lf 120410282221763)) (lf 1892553) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 819749693805723692) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8265123241897275113548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136354878750920)) (node (node (lf 9887652990688889487364) (lf 1026915282369413164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 9371954890327439704108) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 1103473178103300116) (lf 14027399313) (lf 14027399313)) (lf 958549)) (node (node (lf 46732801122309) (lf 94568200896536) (lf 46732801122309) (lf 46732801122309)) (node (lf 136901614297241) (lf 126456051843126) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 1103500669920936016) (lf 14564368585) (lf 14564368585)) (lf 17248821441)) (node (node (lf 1810581) (lf 1008900880973791272) (lf 1810581) (lf 1810581)) (node (lf 97926681115943860034904068) (lf 126458467762266) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114587343) (lf 936849887898239002) (lf 17114587343) (lf 17114587343)) (lf 3440941))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 7822239236948668891180) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 9371927890719907987540) (lf 121510062301387) (lf 121510062301387)) (lf 13503584176538181550126)) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 26941055115281) (lf 15033172020) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972369429) (lf 1103472078994309146) (lf 48933972369429) (lf 48933972369429)) (lf 17114783927)) (node (node (lf 10256632915856673923078) (lf 100065759117336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117047) (lf 8412634131997808754742) (lf 140200686117047) (lf 140200686117047)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 1826975) (lf 139646432870440) (lf 1826975) (lf 1826975)) (node (lf 8412670170696942895236) (lf 8412616123096857378880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 855785095410728998) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (lf 17248936145)) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1117002666804314164) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 1103486373450989606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007709)) (node (node (lf 10268893333) (lf 7527172385566955733016) (lf 10268893333) (lf 10268893333)) (node (lf 106115691389105) (lf 9371972910223507357750) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 7231790286609372577804) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 12953264273) (lf 918839882200645672) (lf 12953264273) (lf 12953264273)) (node (lf 12101460473106039078920) (lf 8412697187890150195264) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 59930162274341) (lf 936856486981271620) (lf 59930162274341) (lf 59930162274341)) (lf 3195211))) (node (node (node (lf 79791760605869320014209030) (lf 327691) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1103496267042521096) (lf 53331750363153) (lf 53331750363153)) (lf 679987)) (node (node (lf 1812111379) (lf 981901276328181844) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 1026940568519524404) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 1103512762401538096) (lf 2023575) (lf 2023575)) (lf 140204310388927)) (node (node (lf 1270031589404983306) (lf 8486484142194890063896) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15235326147) (lf 136352864600136) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701903) (lf 7010501419716539875348) (lf 69825498701903) (lf 69825498701903)) (lf 3162407)) (node (node (lf 1351717) (lf 1144026463994478632) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 9371900862525073948744) (lf 14564335817) (lf 14564335817)) (lf 1958119) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 918828887084269612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9371927886321861476428) (lf 44535388921869) (lf 44535388921869)) (lf 15235375275)) (node (node (lf 11611021453) (lf 425995) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 9372062976718496792620) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (lf 2007253)) (node (node (lf 117108257235091) (lf 8043555118842196099096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116998273120780440) (lf 7822284278442500816950) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950553) (lf 5460866824533992112136) (lf 16711950553) (lf 16711950553)) (lf 3293443)) (node (node (lf 14832279693) (lf 1144008871808172072) (lf 14832279693) (lf 14832279693)) (node (lf 125908377182403) (lf 126458870415456) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 828759099465662500) (lf 53332690018385) (lf 53332690018385)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 9371765739143089799212) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510062301381) (lf 8486529211176512684116) (lf 121510062301381) (lf 121510062301381)) (lf 1958063)) (node (node (lf 1433745) (lf 13690830859) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 17046683700) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972254741) (lf 1103478676735262756) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 10671562903) (lf 109961363914776) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 8043735279319965663286) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584816600607743361050) (lf 7969849198544423469064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260685)) (node (node (lf 12819095703) (lf 1026920777309929512) (lf 12819095703) (lf 12819095703)) (node (lf 1695945) (lf 8265060184905422045248) (lf 1695945) (lf 1695945)) (node (lf 6913024067) (lf 972878685722574886) (lf 6913024067) (lf 6913024067)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 8412580083304722071596) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712335) (lf 9371981942711529554020) (lf 1712335) (lf 1712335)) (lf 1712305)) (node (node (lf 9731940489) (lf 918844280247222279) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1008918473160097844) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967054547) (lf 1103500667102363686) (lf 14967054547) (lf 14967054547)) (lf 2105565)) (node (node (lf 12416393367) (lf 9150485864056349065240) (lf 12416393367) (lf 12416393367)) (node (lf 12953559225) (lf 116561118134336) (lf 12953559225) (lf 12953559225)) (node (lf 14832853205) (lf 8191020978444014092300) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 107598678076771388835266596) (lf 972888582535184458) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821))) (node (node (node (lf 109960827576452) (lf 126453166161960) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580123788) (lf 8265096202707324796972) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 1103463281961631756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007251)) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1117015860944044084) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 134704134553680) (lf 66526963769429) (lf 66526963769429)) (lf 1153061708849987774)) (node (node (lf 14698111123) (lf 9371954879332323426328) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 123158993305676) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382577569822) (lf 936849887495585812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863)) (node (node (lf 55528357437477) (lf 1117009263874179112) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 8486511190180933402696) (lf 1663051) (lf 1663051)) (lf 16040911075) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1026915279751774252) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928820162629) (lf 9150611993433217990732) (lf 59928820162629) (lf 59928820162629)) (lf 15168258218)) (node (node (lf 13758472325) (lf 112155286732811) (lf 13758472325) (lf 13758472325)) (node (lf 16040452267) (lf 1026920777309929524) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1103473178237517846) (lf 14295916739) (lf 14295916739)) (lf 8523800679)) (node (node (lf 117108257235077) (lf 9150359763266782461976) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 7822320307239519846454) (lf 12953559213) (lf 12953559213)) (node (lf 16711884953) (lf 828752500516749320) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 4228112411) (lf 109955995041832) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 136354743648356) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 855785095276511268) (lf 123710025212113) (lf 123710025212113)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 116559775957036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936861435992506508) (lf 9372062998708729348180) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114718383)) (node (node (lf 1695883) (lf 14630469643) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 981890277923356724) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974708232082422267924) (lf 1103492970386636836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 206716307144792)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 1144019871287591070) (lf 9150539923744552026166) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999920078253867210) (lf 5534689831825006821388) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 1581215) (lf 13690830888) (lf 1581215) (lf 1581215)) (node (lf 126457663258818) (lf 9371864829330008408128) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369789635) (lf 855785096081817648) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 7527172396562072010796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (lf 974947)) (node (node (lf 1187977) (lf 1008916274136809483) (lf 1187977) (lf 1187977)) (node (lf 1387172460461588500) (lf 1144026463994478644) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967054487) (lf 1103500667370799146) (lf 14967054487) (lf 14967054487)) (lf 1810621)) (node (node (lf 12416393365) (lf 8265060162915189489688) (lf 12416393365) (lf 12416393365)) (node (lf 17248559281) (lf 126456722931776) (lf 17248559281) (lf 17248559281)) (node (lf 15101305037) (lf 855785093665898508) (lf 15101305037) (lf 15101305037)) (lf 3408153)) (node (node (lf 11476967587) (lf 1008916274136809512) (lf 11476967587) (lf 11476967587)) (node (lf 1777865) (lf 7822338331533634011208) (lf 1777865) (lf 1777865)) (node (lf 1099004218327990436) (lf 7969876249829001691198) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244369))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9371900847131911159852) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 134702523580428) (lf 14027448521) (lf 14027448521)) (lf 2023603)) (node (node (lf 12013723795) (lf 774702701744554008) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1144050653250650164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 134706147819630) (lf 66526426865689) (lf 66526426865689)) (lf 2105599)) (node (node (lf 1269901) (lf 94561490010152) (lf 1269901) (lf 1269901)) (node (lf 46734412161093) (lf 119860995244116) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 828752501456273430) (lf 17114603743) (lf 17114603743)) (lf 3522857)) (node (node (lf 125905692565667) (lf 1035947767908483112) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 9371972920119112007752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16711999717) (lf 3277151)))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 100067101294636) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947140) (lf 8265123246295321624660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315497005)) (node (node (lf 253969) (lf 136348770959412) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 13422362676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1103492969447112726) (lf 1728659) (lf 1728659)) (lf 2040055)) (node (node (lf 30238650343447) (lf 954846689523826712) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 9150485880549023481910) (lf 69823350956087) (lf 69823350956087)) (node (lf 119311307448473) (lf 828755799051681800) (lf 119311307448473) (lf 119311307448473)) (lf 3211529)) (node (node (lf 6375858207) (lf 123151745187880) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 139654620758136) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305041) (lf 1071957877390688292) (lf 15101305041) (lf 15101305041)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 126455380754476) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 9372063002007264231514) (lf 1695823) (lf 1695823)) (lf 17114718415)) (node (node (lf 927837191354318986) (lf 15301959780) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 954873077803057204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 1103512761596231716) (lf 121510599237829) (lf 121510599237829)) (lf 9445854497302812229816)) (node (node (lf 48929945329673) (lf 139648178307096) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 1843353) (lf 15301640232) (lf 1843353) (lf 1843353)) (node (lf 48933166948361) (lf 8486457142587358347328) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 882809992917844030) (lf 15504007331) (lf 15504007331)) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 981868290979348504) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1103478674856214536) (lf 16040845519) (lf 16040845519)) (lf 1007699)) (node (node (lf 1712273) (lf 981896874993221643) (lf 1712273) (lf 1712273)) (node (lf 11437512784544503578662) (lf 1035944469373550644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1103492971191943216) (lf 1728663) (lf 1728663)) (lf 14093884496544902529118)) (node (node (lf 14563877001) (lf 8412670144302153367576) (lf 14563877001) (lf 14563877001)) (node (lf 5570601027) (lf 119860189937736) (lf 5570601027) (lf 5570601027)) (node (lf 1810637) (lf 7969876222341210996748) (lf 1810637) (lf 1810637)) (lf 3244315)) (node (node (lf 12013854883) (lf 954875276826345512) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 8043735289215570313288) (lf 114912455598217) (lf 114912455598217)) (lf 1612353544697692198) (lf 3391829))) (node (node (node (lf 1269899) (lf 954857688331354156) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 1103512759985618956) (lf 114912724066449) (lf 114912724066449)) (lf 1108019663920054450)) (node (node (lf 7748434236364146507923) (lf 918817891967893528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 1103496271069052996) (lf 66526426767385) (lf 66526426767385)) (lf 17249018081)) (node (node (lf 12684845205) (lf 900814488306286632) (lf 12684845205) (lf 12684845205)) (node (lf 55531042021381) (lf 136353669906516) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114587355) (lf 936849887629803542) (lf 17114587355) (lf 17114587355)) (lf 3260715)) (node (node (lf 1026915284114751620) (lf 1035953265466703912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 8265096220299510841420) (lf 13758980291) (lf 13758980291)) (lf 16711999689) (lf 3408225))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 11543150636) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 8412697194487219961932) (lf 1679437) (lf 1679437)) (lf 16040878283)) (node (node (lf 9887797105876965343236) (lf 1144008871808172039) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1103478675661520916) (lf 15101206673) (lf 15101206673)) (lf 958517)) (node (node (lf 10182981044251920580612) (lf 7379472332187444281368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 136351656640566) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885013) (lf 1103512764549021776) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 1548429) (lf 1026915279751708712) (lf 1548429) (lf 1548429)) (node (lf 112713432342723) (lf 136354072559706) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587295) (lf 972878684917268506) (lf 17114587295) (lf 17114587295)) (lf 3457325))) (node (node (node (lf 873787397950750852) (lf 3506547) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 22542605918217) (lf 8043600165833586163756) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 8412724220483030745172) (lf 114912724082829) (lf 114912724082829)) (lf 1958119)) (node (node (lf 81605370723245044590002182) (lf 13422362635) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 15301640244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995625029) (lf 134702523695130) (lf 51132995625029) (lf 51132995625029)) (lf 2023655)) (node (node (lf 10256632915856606773254) (lf 8043600154838469885976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117039) (lf 8486421108292781178934) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909840411) (lf 936849886690279432) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 10671579287) (lf 12214255656) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 9150485886046581620800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 882806693175001126) (lf 1859683) (lf 1859683)) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9371981940512506298464) (lf 7449731147) (lf 7449731147)) (lf 17248936113)) (node (node (lf 3288473609) (lf 17046683659) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1144024264971190324) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 1103489671985922086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 893021)) (node (node (lf 84122774184073) (lf 7822320290746845429784) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575609) (lf 9371981917422762115126) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 7453151215494289850380) (lf 6510321741) (lf 6510321741)) (lf 3326229)) (node (node (lf 1008911880251703440) (lf 954868679756480552) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14027399365) (lf 8486484164185122619456) (lf 14027399365) (lf 14027399365)) (node (lf 13134604257418382426180) (lf 972885284000301124) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 1138728) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 9150503889449974857772) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 1103500665089097736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 111830139851395718072385586)) (node (node (lf 5570207763) (lf 1035944471856726100) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1035947767908483124) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621060246) (lf 134702926594110) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 140203773386943)) (node (node (lf 10404368998033136959498) (lf 8412724187497681911832) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 69825498701855) (lf 828753600833699860) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 29139809902627) (lf 981901273039798312) (lf 29139809902627) (lf 29139809902627)) (node (lf 119311039013001) (lf 8265123239698251857992) (lf 119311039013001) (lf 119311039013001)) (lf 16040911015) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 954857684640104492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (lf 15973761226)) (node (node (lf 13758505101) (lf 1138740) (lf 13758505101) (lf 13758505101)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1103500665894404116) (lf 5704933443) (lf 5704933443)) (lf 8523817079)) (node (node (lf 14295408787) (lf 8264916047727113371672) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475160) (lf 8412580088802280210486) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101272217) (lf 828739306377019400) (lf 15101272217) (lf 15101272217)) (lf 3318163)) (node (node (lf 990895282450497676) (lf 100059182432296) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 7231916400593078714404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 105564659515436) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724033677) (lf 9150611997831264501844) (lf 114912724033677) (lf 114912724033677)) (lf 17114718439)) (node (node (lf 1695889) (lf 13691347020) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 900825483422728244) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995510293) (lf 134702523777060) (lf 51132995510293) (lf 51132995510293)) (lf 1693419988264583256)) (node (node (lf 12282175639) (lf 112160387203096) (lf 12282175639) (lf 12282175639)) (node (lf 864796144030826654) (lf 8265096208204882935862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 7969876220142187741192) (lf 121510733373595) (lf 121510733373595)) (lf 3293453)) (node (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 1892553) (lf 8412634137495366893632) (lf 1892553) (lf 1892553)) (node (lf 6913024035) (lf 999900283486847014) (lf 6913024035) (lf 6913024035)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 8486367059599694495788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 134699302215688) (lf 14966989007) (lf 14966989007)) (lf 17248690353)) (node (node (lf 1187981) (lf 918844284475113544) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703204) (lf 1026932871938015284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777875) (lf 1103503965637296166) (lf 1777875) (lf 1777875)) (lf 2105533)) (node (node (lf 14563877015) (lf 9371846792941266337816) (lf 14563877015) (lf 14563877015)) (node (lf 12953559217) (lf 119859653066816) (lf 12953559217) (lf 12953559217)) (node (lf 14832853197) (lf 8781316788803793485836) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 2886000675) (lf 1035933474257109032) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 9371954901322555981888) (lf 14564335817) (lf 14564335817)) (node (lf 13134604257418382180388) (lf 972891881070067792) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490125))) (node (node (node (lf 109961364447364) (lf 136348770959400) (lf 109961364447364) (lf 109961364447364)) (node (lf 846771849111306380) (lf 8412670155297269645356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632368042000) (lf 1103464381473275916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219)) (node (node (lf 12013707411) (lf 1144034160575987723) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1144037459110920244) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 134704671424600) (lf 53332287332377) (lf 53332287332377)) (lf 1153061708313116862)) (node (node (lf 120407194820755) (lf 9371972893730832941080) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 125358016593996) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 972878684514615316) (lf 15101321435) (lf 15101321435)) (lf 3326247)) (node (node (lf 55528894308389) (lf 1144030862041055272) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 9150593976835685220424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577847527) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (lf 130857051963562)) (node (node (lf 112711552835717) (lf 119856096297012) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1035927976698888244) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1103478675795738646) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 14295408773) (lf 9371720692151699734552) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 8043681236124437119030) (lf 1581245) (lf 1581245)) (node (lf 123709622493385) (lf 7969732104954111623176) (lf 123709622493385) (lf 123709622493385)) (lf 3547567)) (node (node (lf 6375596059) (lf 112155286732840) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 139653278580836) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321425) (lf 882806693040783396) (lf 15101321425) (lf 15101321425)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 1342097980676988938) (lf 119858310889516) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 990906280989769868) (lf 8412724223781565628506) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114718439)) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 1026926274868150324) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726246480931749908) (lf 1103496268921569316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130777)) (node (node (lf 13745439023113) (lf 125354526933016) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588483047582) (lf 9371900852629469298742) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 999920078253867162) (lf 5682263784414951669772) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303)) (node (node (lf 1843359) (lf 14227767336) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 8043735284817523802176) (lf 1646665) (lf 1646665)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 3178821))) (node (node (node (lf 319495) (lf 774702708119928856) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 7822320301741961707564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 1103464381204840456) (lf 16040714443) (lf 16040714443)) (lf 974931)) (node (node (lf 11879456905) (lf 1008916277022687304) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 981901273039798324) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 134702523875376) (lf 2023641) (lf 2023641)) (lf 140753864720572)) (node (node (lf 14563877013) (lf 8412634115505134338072) (lf 14563877013) (lf 14563877013)) (node (lf 9445602264933595545776) (lf 136352327729216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843421) (lf 882806691430170636) (lf 1843421) (lf 1843421)) (lf 3490073)) (node (node (lf 12013838499) (lf 1026930672914726952) (lf 12013838499) (lf 12013838499)) (node (lf 14564270217) (lf 8265060189303468556360) (lf 14564270217) (lf 14564270217)) (node (lf 1892455) (lf 7969903274725300846660) (lf 1892455) (lf 1892455)) (lf 3260753))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8265123224305089069100) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 1103496267310956556) (lf 15101206735) (lf 15101206735)) (lf 1859795)) (node (node (lf 14161207443) (lf 83566373699608) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1103492972131467326) (lf 66526963769417) (lf 66526963769417)) (lf 17249067233)) (node (node (lf 1548443) (lf 819749693805658152) (lf 1548443) (lf 1548443)) (node (lf 55530505183301) (lf 123159530176596) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862863) (lf 828753600967917590) (lf 140202833862863) (lf 140202833862863)) (lf 3162411)) (node (node (lf 125905692565637) (lf 1026943867054456872) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 9371981927318366765128) (lf 120410416455883) (lf 120410416455883)) (lf 15504023753) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 126456052375714) (lf 7084369473998944649260) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947084) (lf 8412697198885266473044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 647185) (lf 139647305891892) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 13690830900) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103496267982045206) (lf 14698569923) (lf 14698569923)) (lf 16712130743)) (node (node (lf 84022336846697872777953286) (lf 1008889885857579032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956079) (lf 9371846809433940754486) (lf 69823350956079) (lf 69823350956079)) (node (lf 136903762026649) (lf 828759097586614280) (lf 136903762026649) (lf 136903762026649)) (lf 3227913)) (node (node (lf 1302683) (lf 125351036878888) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101272273) (lf 828755801064947750) (lf 15101272273) (lf 15101272273)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 136350985551916) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (lf 2105583)) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1103478676869480486) (lf 119311307415701) (lf 119311307415701)) (lf 1040507)) (node (node (lf 1261056275853262868) (lf 8043645190834743672856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475369022) (lf 9150593966940080570422) (lf 21475369022) (lf 21475369022)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (lf 3178773)) (node (node (lf 1581201) (lf 15435874344) (lf 1581201) (lf 1581201)) (node (lf 48933703852041) (lf 9150539929242110165056) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859779) (lf 936853188446388286) (lf 1859779) (lf 1859779)) (lf 3457353))) (node (node (node (lf 79790579942186610048679940) (lf 1008889888743620632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460059301) (lf 9371846803936382615596) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 134702523547656) (lf 1712209) (lf 1712209)) (lf 1007667)) (node (node (lf 14027202705) (lf 1026932874555457612) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1117009263874179124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 1103496269726875696) (lf 2023647) (lf 2023647)) (lf 14093884496544902529086)) (node (node (lf 14564139161) (lf 9150539907251877609496) (lf 14564139161) (lf 14564139161)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 6051207677487115059220) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 15235080355) (lf 981896874993221672) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 8412670170690432434248) (lf 14564270277) (lf 14564270277)) (lf 16040911075) (lf 3424597))) (node (node (node (lf 1400971) (lf 981879286095626284) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 8412724198492798189612) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 1103464382010146836) (lf 15101206733) (lf 15101206733)) (lf 2007157)) (node (node (lf 1220629) (lf 1008889885857480728) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 1103500669115629636) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249018049)) (node (node (lf 12684845197) (lf 918828887084204072) (lf 12684845197) (lf 12684845197)) (node (lf 97926090784102505085681668) (lf 139652204838996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070879) (lf 972878684648833046) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698520779) (lf 8412670172889455689804) (lf 14698520779) (lf 14698520779)) (lf 2040037) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p30739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c0ff40a7814e1ce440d87f50ad11de63bc82389e9b09144bc4f4b889e19427a4c4e105fd3d1e39c80a69e8b0f8c0354efd80ae3bf27a1c3d900d93d0622680bc9e7f037c79ec44f01793cee09980151dc53ce60a380689dbf00f476f474590361d1278ec3cb07691cce0538f1d0e653b0e76180a69d3709f474d47c590761f1279bc07f051202f279ac053014e1ccc41c871b00c600141014f33857202f2798c28b01793cbe1dd84669e4f065403a8f269e5b033c05e4f2b81b602f2794c2d90ed93c9e07482d90e113c96040844b01be02f2791c02b01111cee053873b0fee20743124f21817a3c7e15c808d04e11cde39b80a69e3b20e43e884688e6f1cdc76b80628e7b1cf40534f1b8db615b278cced70fa93c5e39980a69e2b0f54273420384060832186c6bb0619209642088250ccd3c4e13b82ac9e23014c113802f00bd3b2676b878e9d470264137476d80a63b243fb876d0416002c0028ea29d93014c39187511d913b0e76182108f4f206c3d34efd81d2064c03b82d902ca3bf4787c74d0eb93abe00880a71d5e1c1a3bfc7f70efd0c86072819500ea0c823ddc8290f753c360fd81ff0ec307541364321864205943d487f70ec13c2e02382611e1307540fc47358e6a029a758c0a71d620592783c0d105793c1615b826c9d77074c75d4f0382aa0c4a780c053018202140308eff9dae1caa77ec0e9023d3bee1468334846b01dc11a4ee58d023b9277cc2a306811df640d877c9def1f643d587309deb20bc3d84ef387d601c2778c047031d3bbe3588eed8d9220b4420883e9dd71e643b9c8210ee53ba60758145034204ca739c681091a13d42a08e728e2b1c543f14ee785163a4a772c68f0d611fae42087ea905f20c44174e6b8e76029a359c6810d1e1acc2468541105a12cc3eec8410fb9213623f8650909721344258e6a8e831d0441d871c9dc703540a580689dc306b417581328ef3029c75787788eef20e43bb4edf819a01a276ec0d907d201c276dc1b101793b6619d82ac8ed320a43b44ed790521c7a741c05704523a0a090c05502411c2602a87089dab03742cf81c69da702e419c4e998d0e0b3c73486b09c5700fc7154e83805a017a394c83b0e51208e74c82a88dc33a0c37047198e32212c72b48058b92199c41188049da320ec3bc4ec39d861da2765c0571d953b3e061824b05513b3639b80a69d97073c1064ec980be000c08f478d8e5220ec3c64ec781023b1622580bc9d833b04053474d90521d32761c8290e6d3b0639c8e29023d3afe0e987918bd60872384c0a70e6e1c243a681268e1f1c3c3c8474990721d2275ec5fb00d93aa602a8ea89d2f017c0538e970e353aee14b82e904353a8640d875e8ecb3a843b24eb98326047a75bc29705f53ad641c87648eb720ec3ad4eb3814e3ac63ad8eaf90761cd2756c34906693aae05582bc9d5303a4753c0a70e6e1c243a681209d4b03ac099474f8e9e206c3b54ea3823e017c3a48ea190721c6a74fc83b0e81208e42688229d3b1c3c3b642038eda029c387873a83f707ec00b820282e301f40b84e9b839e082a0b8c0f302e13a66053878b1d2f20e43994e95852e3a4e0e9821a9d230a5c747c1d304393a360ae806e9d17035c744c04300d93a1e3478e670dbd3a1601281f887bb010c1ee4e8390961c6441ec83d0d913a0603e81709bcb1a3c6f24e7f876a39f622c84e6866711642d24331866602dc1984e7b81720cd273cc6f50c5e1baa3d2c68d071e156426147178e2e1e9273bc68d0a0e1af20eec1dd03be19f273ac1bf017939ce25987e30d661c5638a88349ccf212c38c8e669ce304bc17d4e6f811e10ea736c371087539ae3478e569cd320b43cac8410f291c4e41787130f620cf2733c82b0d5d399614f833c9cc71a7c34486ff06061af20a1c755028539860ec80269cbf1a5c3704e5d8f5a1e7e426879e9cb7163c3ee88410ff9396634684910a12156c08984c49caf1afc37047978f2e0cfc38987b09cab212c42687929ca7156c36b4e1f85a21b2470f87969ca3153c36b4e4f890219423efc8310fbd393634d86ea8eaf1c543ab4e4b8fb61fa642687e89c93036c15e4e4790621e5a722c2bb056602f26fac66b1be9390e18b86d69c830a4c1204e3f8a9e0ffc2194e3d8b1e38ee41788310ffd38e634b831d05b938de0ea825f048138d627084db01f9381e1b38e069c670aa43b288390f1538c637c8e2f862a1b5a716c6a7076938ae06a815300d538a640d874e9c4f0ed42f0c5e10bd317a433e4e25816a009a711c6830b9e388636488091c3f20c442141d983ae076433e4e1d8d4e114c1da4e1b82be148a70cc45d0179385e2aa84369c2b19c433b84e69c2703540ae83e100d538460ab85228fe320e43f84e0f8aaa10ea706c6890d361af2705c0d700d938261f1806c9c0f020422984048b47168c2ce86d69c0b139c3538e029bff02041b08dfe9c0711341e38e0186be0ed21eec0d907ba01b26ffc423089610126fec6c9067a20fc42087ae9bf715746fcc3190dad37de3368df5862e37ce2ae86d69be314a436487e9109a20f26f7c1db048137b634086b10b9237ae41688079082201a6f4c6c10a86187412886c90f0e20844224de78aaa1b5a6f2c6b10dbe378e4158de1909a212a6efc68109ee1ad26eec6810d261aca6edc495092e009a357c6810d5d) (ReplayFast.packedGroup 6 0x17321cfc39f00320ea282ac6fb0dad414e069809aa0a3012421483610741413e160879d059d41363f18842a097158c29f8590a093153424984c4a08f20b481150458fba201c2e390438cc212c2820c54906f6108281fc4910a06131281ec493099140ee35582f8a073124426350378922131281ac3990ba940ce1ff8feca0631c0436b502f8fda20bc358502d8d5604bc17c502b8b66183a814c54f07fe14d2813c6ab025e14242734fff8ab6130a295c5630a551ffe7ff87fea04b1f8c41a86aea0471a3c357502185260cd280fc82d0d5d407638186d6a0370dc42e35019822e132280bc5b70b6a009a80ac45f0b1d404e27684b106e210ec22f8592a023126429b4f3385623cca807d00f0dd13ff62a08ffca01f18d4319900aa01b18d405e4ef59dea0cfa805c1c1036e02f2804c1130989401e1498e36a00b1b2432986aea00718a437550019dda1aba7ffc82f0d5d3ff6246852c9ff701e422388029e5b01ec7964ff9802a07e27fbc54f0a753cf60d280dd1e793fd63a487269fe71a2c0ff4ff18b72183a2bdc57b093214d2704c0431c113fbe2e983a3074e0f7c2a684c49fdb12642a5856f0a693fae0628037082e02222d0c185030616827afc1870dad0f9e1f380708bdf17047af45ed8bda17bc33e4fe98aea1692177c2e705de0da61b583690cf93ac603b827f1d611de603b827f0ef13f9e2aa84329fcb1fd42b5434f86aa0d3c36b4fe38312061c3274fe1889a0ed27efc49109853f5e14680db1fad3f7624685289fb7072c788876504153f661eb806a9faf0d2415e4fd58b2e071a7e9c6a30dee15d43764fd180560eec20b8fcf80c23f3677f80869f970efc0308fc98e4a1f642364fc7835e04ca7e2c64b0dad3f0e32386d69f8318f43744fbf868a0cba7dec6290c253eee29f87109f730a047664fb7817612227dac6f90dd53ece0d8832e9f63156436b4faf84fe1d643bb8fad001608e27d6c19502c9193e32786d69c3306c470c4fab8b7218523d2c50509221e927d4c62b01793e9e18c826e9c330a6c70c4fa58b6618527d1ce9f020d3e863ac81669f3f105c04343e187c201ba7cec7491ee53e6e01281fe9f330b3c3ca87af06793e5e3a782129f2b0484385ce290e153e4e22684889f2306340c58f809f1f17fc0fd4f8d86be0e827c5c02507453e261df80649f0f12b40834f858dc61b5a787c1211e1e059a7c1c6e706613e0632486d69eff0b5c1974f7d9dae018a2d0c5a10dad3cbe06383bf1e5d3dee02080689ef30d1c1844f778d461ba27bac1ad1d493dce0c980e902413dc61af83cb07490cde373829b066d3dbe71085cc9edb0cec1974f6b86be0e927b4c74d02413d9e3c582a89ecb1b247b1c7b3067d0d8e1b283630cf93d4e0cb88029e5f110c2344e0d8de63832793c6f70d4615d43744f238e92048278dc1850dad3c5e06a8153007e01a2780c0dd09113b0e3e788428ecf1d9c743c7290109397e3b58e29024d387635582fe9bcb1aac17b48498e9a049a17eced104710bd617a867505f9211e01580848407015c101484580ae3b0a370c6bf0dc1210670e84e6907f0324797483b88923c6a41cc2831e4d20c60398f0090531afc6f2482180e63c8a40fc6bf1d0d207635f8e5e80c7014c031405f80a6017a030c05300c1019602980648a571b0429545298d8214a22e5c6830b95173634185cc82cb01d40b2420b80ae082a044c0730111059e03a8166810b01cc04243f180f20fc2107c057041d084e02b8212841b015c106421180ae0842093c055024d048e02a8122824b0154092411f80aa047a1f7c07907dd0fce03c83f2810f01cc043408b80e6022a169c68705a50b4634382d085ab1a1c16a44b58d0a12d225cc685097112de34284b689671a1425942cf8d0e0b3a11cc07704710fd603c83f48d631a0435846dd8d7e1b72296c6c10a591ad634086b489631a1425846df8d7e1b7a11bc077046d173e34185ce8b8f1a0c2e345c98d06172240dc14d1ea5204e41888128f4720c43d148099062202240bc841107d1f3642087cc8f0721043c1476390521d8a3a1c8290e85200e41c8f168f8720e440b47b590721f0a3d9c7b50f651e763da879c8f131ed43c447758f6a1dd2400c80310011fbe40187ee8fc7200c3f147cf90061f3a3e0c8030f81205641088148f7f20843df480b9042202a3d5c7ab103d1fe63d587f88fb31eac3ec47bd8f561ef23fbc7f710391fd640d87f48fcf206c3f3470790761c1a3dcc83b0f711b2642486c89087211c364483f907e1b22413c8450d911c4642186c88ccf209c33340118e220042386c70d00211c2e38580108e0f1c1c0084e9b80ae3a6a75cc0e900aa3ae273bc69d1ced390603f8e409c6f01fc71b44058102101204dc07b0135090603f82409bdf01fc6f744c58d1a13122eac68b0ba9132e34684ca898f1a3426344c38d1a130a264c68d09911af634486bc9c1701047054e138086384a771c03d1dc53d860d0814d02653d7e2df80268e3f1c7c414878f05591e1e41087869d07031c7414f5d862a09a27adc63f0dad3cee0d0814b1e753d6611282a89eaf16243bec4990a751bbe31486f50ddd1d7e3be875e8f531fdc3d447cb8f561f2a79cc03f1e711d6641c87589e7f01f40d58f3e9eab07bc6f64f5383420bb40994f5183a60a642f3c5e704393d3e0d080bc8e73)) (q (ReplayFast.packedGroup 6 0x460e2a28590a247186c8915181820612e2104cf110e360824401517f85823e62690c225044e34828bed101059d45ee76482a8a2f31ee41bf50678dfe434272fce5f0425360618b81c69ae334ac6c081371ae11fee83387faa2ef0c7440e9175867a21563d98854a2e7096415e51718aa21b5a8b7c6f31ced45b611482271b19437e36990dea2d709dc101516983960a1410651679ffe04628b2c4671efb3df43ea5163807a033403543e180860f82712ce250769458622d83b4a2bf16e430b515d8dea3f028adc0b9015e053c0e351598852455e1b08404a2ab03940b351538d4a1baa8a8c1dd04351f261f886210fee1f228a7c52702cd453602a819b1cd5452e2998e06a29309f410951478332049a8a2c54f07ee15ea8a1c0cd00d91dbe8a1876e8f0308d43c091438f5618826b0cd610c41446677a86b48bbf15d47938fd30dee140c6b291190b4a3ba417984910d1a130c2ef8e02a283087400e80bca27f20b440385c6a27b18bc35086e8a277187420e5139892244de355867ca26318648984e2f8e0a38ba89ac03f00dd415e1bc9057096a198433285cd22020b4282bc7e10fca202c3ce905685a7198c169510f825e1aac8879132a1ef195c32c90f6a1cf1a9419290e6a267126482d8534a2630ddc2e3512f8cb21ac2896c4930b2e167c29b8173209144ae0d19084a253198425585cc9c6f16cc7d28e370c1d449e1ff84388f9f16a430c85c7083a1f3c406511d8b6608ec308503f8d9a0fe421b48c98a7e158c29448c18632026413648bd863a0cfa28dc51b209122de040807f1f5522ce782886691471c44434ce47059d219e43388c50d02228c43b903f038622e487e8869105a205c35f90d7119121a62a2853f116643c445b486790ee228c4348013003a44742fc88c10bfe22f40fe886703da081c6c44e798d4239e2892c40d1b89448e0f685cea2431bfc73b511f810201f42a88538a23b02cc00e821aa23714348684d5f8aaa357a88cc4910aea1a8c273510d810201fc7d2807b003e004c88646678cce445e3f184b0a22b01ec00d801300fa04640c7510b8ab60c5c88551138aba10da46fc61d11bd444630f86dea21f144c27348e58a962392886c439086e11e41d2510b8d1a4072442c08100fe2212884c2d10f3a20dc35748858c323e94442510780f6004c03f801d03fe09ba882c07b00fe09b2881c5170985440640587989e0b0c5478250ff85820b4287ec6930d6140fe040807f0c363e9445e4d658aa640fa6b0c7f71cd521a643490ee9abf020403d847f086d2396040807d0ae214e246fc08100fe186c46f4869849202cc00e821b1146223c1838317068e070c1a886ff0d12394c03d801b002601fc00e807d0232063c29e855104da07e487e886911ca217443f810303d6357c6b082d91ac943f6160885b116622e408182d121e643ee27790f9891a12ca878c08100fa153487850f7896643d616890f38f3a1f92878c4930a7543be0dd830ea1db01ec03f826ea1d7004c00e81f8a1d300ac02f50e78df21bb22efc5df0cf9439628a90e38df64342870c31500f6004c03f801d1c62437e7f9826ea1bb209c40585c6a1b709bc86cc013003a07fa869d0d30d613c1603d807f1e09237e7d288dea1af020403f8fbca1ab1a4c86a50c58f3a431286ac2df0d5e434e38b883699e3020403e877c882300ac0308eff10410926774801b016204cc0a78e5911661a14451807b00fe3d840de88b90a8a1044367831910ee434446284ed1bba356c6d98cf1105a092440b441180f601f40c786cd0aba154445788b70d82104446290d18d3a1af2208c5450d0a020403d84ed1bba356c6e6882d0822205a867d04d096143363148650a1971a04357882d2193201c40b865b0b91431e34e85150dfe1af2862c8370d61430e14881db043943061458e8ea17f012404d50bd93d627741bb89d2a17707840f1867ca17301dc13a8e6aa0a70c648294f1d86be3c7285bc0db06a20af285ac079088a200a859c283033a3b32858c58d0ad542be06d90ad834602f2855c0db2153069405e50a79b8e0eec6e750a585120964851c1d5048142860d1828d06920cba7bdc0d51ef5212e425882aa13f37ac358509d881a10246a25097a12e0c4284dc6811dda377284bc69d0346425a84ccd4b027634d284bc1c70a1a1bf484950958dfa1a74286909386121af2171c0dd019e352216dc2db0cb20b8a19bc34705ae0cdc18450918056103404343ef8a4e0fba847c0e5026e0592846c04b0231422e2f88222a1130a3415e400f888e0a04062840d010e1c9c3bb87b507e2003c11c50878e52021a83bc0c9087e3a9a19bc6790cea19ec0af814d05ae068c1a384e708b241dc84283369f0f00e47c3508580fe0a4c05e433783460cdc30850838e86041a840c1891ebd1d061de84ad0e82018283fc0e301d234da83ec28d065d1d063a08106a0f703e47405079868e0cba83bc34703460b5c83ac0ad065d3a1e743871c9d4f01547534f69809e174c0ff416583263da43ae8164a0e7013c013505b88a6416a838c1a920df0a4c197506d8a06142c1d0506b81a2026a834ce470f61419e6f086dca0cb16a42e448058b522012831c6ff0dad41862a986d6a0bf154c261505d8926130a71bc2951c6d146628c9048a0ab1a2482a505b86ce0ed282cc09904e1415e16983a98cc6) (ReplayFast.packedGroup 6 0x413e343904ea5f30a8c6fe52f7984a150c60152f594d614fc53652f38d0e205a978c1f125911c4e38986b0a5df07bc65752ed853e0d02975c61b102d445e88b880c92f707c40f7897a9cdf157473752e98a82152460352e78a82152456552e583e2388a259c10309654b8e081929ca5a71e7496952e189d60de425852df8a82152460652dd90121ec296dc04f07494b662ab85a4a5af123486752d586f64112969c659059d4b4623d918c95c715042a28ae2980b15042a48545180943de08190f6a59f026480952cd89da2cea95fc555257d4b2e8be906491471a1c45152c983d627aa87ad0f509714aae955880ca58f07bc4c652c58b521a446f64aeb89da2baa732c31b1cc94b0e3d98ef8a19f1a14867518ba3163772960c6ab025e139a95fc47f0b494af634d86e8a5771a4435852b988be187c3284eef8d023bba95bc4ed25414ad60f892b385820b3a8d8d1b10d910dbe012801906dd4abe05d80af255d4ac6388880923c9413e82786c8a55f0af4954436f86de0d848ec52ad8baa18041d0523589da43de87b9234a5571f8c25c5047a08a411a954c44b08ae1942953c1ef20c94a9623187cea54718648f15233a46612da950c6872001413682684b89c4338842e4518b8582462a94fc29b0ca14a7693886aea53702046ed84c3098a0d840878026a5334a5c5f584fd12cd4a5e27b84fb12951ffe3ff8590a52b1a8c33e50198ab20e6c80c5293862a418a948c6810d062bc2947c31d24954a360d48334a517036403652898046006408c527f8d16026418c855d24fe48ee36b864b247511f623e80bca50f040c1684e73820639ca809c4ed20261ad2942c313195d4a0e34b831d0dbd4a060d980bca4ff1a2c04c83190aba498a809c55d105a20d43ee8801202549f637c86e8a4f71f8c4065249a492214291ac6af105a1e543ee9234a4f319942595277a3161ad291fc6bf247d49d641686b4a343205c388882d1c8e468435852739c8e0b52938d199105949be24688c8a05f1234464868f205d49b624e867ca4d71a6c8ae4e4b891a3ff472584b0a4d3411441652678cee04c407e52658ac6212a931cf81087549860658732a14f429c694525f803207fa92ec6690dad496e27684b8a4b30ad413850638d12418a92bc04b04e1495605b81c6a4a738ec35a52519e6609c2812d0250961493e027843aa49b0e4c21d524b9dea3772924c82f1dc9491e72382d0a48b1a043428adea487067c05e5241856e47e291fc817105a3b9291ec4eb09da2fca91dc5d304e148e625c90f305a948de34d86eca46b12cc919c66505a148c635f868f20013bb677686b495331a3c3498a98a45f0c2c677522d89d613b4562492389da13bc491522b8d4e42ea8b2c0c922c91f2622387c8a23313ec88c4fef809e3fba758c1951d611de60ca8778a21f126488747cf86ee1f3a859c057216542c622090b0a45309fc19151bb81ca46ea8dac035236943ee2a090faa29f065c8a751278a9e449a896c553225944e634691389f3f03147cf50af851a42ba0b2c0e902c914ae29f852a9fa303147e8522784fe08d241dc19d107520c6015883090531a0441451038aa6440a900c04f24013bce0ae8ef2a3eb06ac8fa518d8aba4632886c5552219177e35185dea1170a648455225863a2072911c0d71e8520860608820a42b1be490a51e98bc647a288dc6fd2235221630e8884a27b1bd489e5143807a450a863c307218d39363798e4c9bdf0a446f752218a0a3f7a477c6bf0d8223ba90fc1f104a9487607f82d4a437145c2d252198ade142c2d2521783da218290ac32522a5484e0f6861b20c948461458220a41f201c3b8520d804200540ff4fb58d463ed2905c3691fc148263b2805ea12f0d1c84b520788ba06c43738588a293073c8a452058afa40424e8c37b06f22742743c02b1d0d480e0e582830415480612c81fd8ba607540fe497392e6017450151ff892614da8fec67d06c647ee2de80269ccf1a3c73351f98e0619428fbc5e522c13a1e0608e8700bd3bce06a8ef2a3eb11542998588a3e703cc77051f18b7e0ff430751ef81b6071c15e91ed8aae0c6481851eb80320d848b351e98ce219ac33b81dd051608728f3c0431e89479630c85c6a3c71a442d4913f0d61478630c8dec8ec716a4358882d100e209436185c683e71cac3b181f2a3bf156c26451dd8a8212342584e679cce1b728edc0ff1ac9474e74e820ca10f038c84391d2a3b307e42ea51d78aba10e28eac6f50dd1474e3a58120a3a30b5c83851cf8a8a164a7d1cfa30e95473637a86d6a39719cc33d82fea393061c7c051c781c604828e2d0490741470e2ad91b6a383057c18951bf8a9e10da8dec55b206d46ee01981068e871d0c3ae51b98cee13228dbc491099146d612580888ea715a43fc8752a367072c10547158e2a1ad28d8c79d05a939a63588e6905a146be063822904ee200c753871b0006017a8d6c1cf040546ae30d81f105aa46a688085ce9d9709f47654fdb844e3f6a425c84b1dc9469e3b4820ca0bf124482f51a5a18a43fa87cc54121f1468e1138d98a3431964168519f8a663a028cec5a90b8d466e1418f28a3331e5416a51978ab240da8cacda7045236da8c9c68b0dad464634786dca31f0ffc307518d813210ea754c1931d51462e41691898f2a0b3a8c3c1f10c36173a8c2c7031c85))) (q (q (ReplayFast.packedGroup 6 0x151c2c78e1d88c62d9a6ebc0991bae0c64345902b223a4ecc8288e1d1cb24f02903c22b044a3462892c46307893876828808d00f64564249855b017a05ac0d285369baf0c64345808b0aa23d6a045c60101153736355849d059219f2045c5ff0115370e99986dc81171a2c18c808b0ab63d6a6aec55b1bb6009c08784c4985713ac5b24bcd89e213b45af4afd831e06cc740408b8c56189c9db860b047a08ec30f83190d16090c31f86410c86087436b8557224a062413881e50ba630ac0458ba317e248b45e68afd0d5620a4772831b105a0bdc3ca931e979b4cb45e68b709893157c924408b9856187c62493bb265a399c6ad8db91b9a030c207844506b6022a615c61f06260c2c61592070abe49245b88b8f16fa4ebc5b24c499aba37646dd8dd70186103421f808b06b24582615ce1d1b862fc66248bf11855370e9d68b731b8630d270ec2bf1c3a481a9ddd3bb1721481e960849b076938769038589035e38729d6cd5d1bb2375c2068b72a24b1a2c18c863f0dae155c9db823b0c5601fc892532da65a2df2999d2831602158c57f532d96e20dd45b25125a502148a61acbf906ea30d2738c6ab1ce1370e5b99277275a0dd45634bcd9aae44946e14bbf8132444a5d3c12f05e92cd69998b3495fb20a418e8b2f09da2bf25d1cba3174e2efc2758bcc97474cb427884ed174531265fc8c3509d631225f8c4f109da2fc29e6c7dd171247745bf53cb9b4245b468f53c9809a04629e3c31d160d4f163d18850a78703bc078867ca78302bc05c81c6a50306e4940538583460cd2045c3f1270a022a9dfc5510a694ef61608b00a7772d9c5b993af16fd4ee69598b089cab395494153b786321a2c31f86430dae062413653b58d7637123bcc1cf0ef14ebe23193ae988b27e41038c44a767155c81852df894214da605cc0b24924b7a9d8ceeb059d4ebe1ba84eb1bb149269249190a75b49dc57052f7811a09b2717c5571c5d4b7e96f92f6a757396448b53a9923a13f455e53a7a74e13c427a8906a74f295c27e890aa74b0b3425b53a386260bd29d0d32b0d5d4e7e2fd8ad0a73b0dec9ce4fe98aea44f2611c6f71fd11e262ab905484af1e2412b4c0b981615042a18c009817308c2a48c0aa73b0de45ec539b86f2448a9ccc3772245403e37b900ea3f7156c262517da2fa17222ddc6a70cfa16ec8fd53938c364e4a9c4c68327114e5e2a289e6a72b13ec92553158d1e186c0f89314a7271a0c0f8871126eb202472382d5059e03fc331937509914e462829036a71f1e0c3d7538d9dee119a9c5c0cb08d14e260f89000a70f49ec8ee53858f6a1c9a9c1c6f50dd54e0637a9152a6ff032c13d8822a6fb18d473a537b86f60de45eb537981fe4b1a9bbc08101794a1e1609286a4f307c493c530383de4c0a963c507206d49e69638a1a9bd307ac1518de89873156c61c8371230d387e27781030e22387c3ef9278a363151408191b0a6eb0dc42e647fb8ff616429b9c54525e9395672a92b2a6e3044c28f84c48f0b07c43c282548dc31a5437047898f12203a434c66510d14dbe2a2853f15ad23de0f688f6a6db13ac1bc91dca6d7187c7265369867e41a41685367840e176a23ec38f0a3911c6238847ca6cb0dc461c536386f22aea9b0c0d500e14d7e27384590b114d760228118a6b7040c87a535989f22f8a9abc0b909114d5624d9294a6a71a049185351a5861b2272dc37508c613ac72d91dca69f1fb43ef91dca69b07ac1518d90a69701240c753498aa24152742c04f1d0a0e829a3c55d20a94d162a3854515914d0e2a3923ea683117c2af858ea1f7040c87d533f89ea43da60ec55f0dd930166028c1ca67b0dd48ee4e3d9c7a1aba99dc0cf01354ce60978e1ca66f005c01283a0983b30742a3853f17f530765fe854318394cd632b90cea00340143ce82cf0cbe1964800512fa25e0b3a5f7cbef12bd4096332865920492fbe27784f317dd30ae61584f717c94cce59f84eb16394cc6160869305b938167748e04a65b4cb45dc532f85460cf2916d22d158a2bb42758adea45b4cbc91684f715794cbe56084f115b14cb627b8ba0965f2cbc2788b1892bf25ac4a684eb12bd496e2a2925a9c971504725532b8d1e1a4c3488b46a3b3009400c85b523b14ca62ad8113037242fc0c75327815202c40e3532580fa01ec0c7507780f241da70fc6871c3d47360c780cf038d401641b9004a2771a2c8e64ec39d8644ea991c46322754c8627d84f71cb2253a28ec55b02261474265531f857e0b3a8bad1750dbd4c760f582cea637156c61cc49118714c66941831d22e949ce0b1852c8f0b49cc3c2531783d64aca96bc6c125ad47f635091fca57b1bcc95e4c3b9876194c32f9108a62b3b94989cded105a198c8c4517d8cb245f2421c61910854c4635f868f0c323bba987d2710d691c4e18d8712a61b4404832530b8a8e14fc603498583e207bc4c24c398a0e130a608cc390a8614fc6084c399872151c60553098d5216f433e530783e207bc4c552478ab202541cd843a9ddb1a047764c3b8d02491a606cc3b0a7e151c6064c3b9826150c61d530588c6163a5d5cbab175a150c5e14bab8a7e151c5d54c37981e150c61b530383e2260a980c68120014a8602683a2a48f4a843888659248d27de0f589f6a5ff147426252fd9886151c60b52fb8a9a124c027804b0991) (ReplayFast.packedGroup 6 0x16cc5d5816b82d650ac1b88399181a2e7461e8b73172238741f693e70abe4c7a70ec6b5105a1f3430e85471c3a107261eca8d14d22a144c68a5f0d6a118c41987bf078a01749d54c0d864250ac0b58399281230341198f09264630f454653238d021ad44178a410e2218745b94f098d822e22773c38d1d871254264416b8be605aa733ce671702150c5b64e678a7e151c5b544cd8c4e18420b5d42b1f3e05fc2d984cd0b6605ac2ea905b27f105ae0b5832116ae3b0c81593f90c8619045c78e67147d29f65ab8b8f1cce29f49ea4ec386e20fb451f8b8f0d7e2d945558b7108c61a1c30e85471d85399e5b289c115562dc4231934c88430e7499186cf084105ae2d9942b1f3e05fc0b584cd873240d421d86410c223c24248901882d716cca158f9f0d1605ac2ea8d9d09264bec2618f0903f218447ad8177099a40426ced3f92812501c0ea940a97571754a158f9f0d1650ca0b5c321285616cc5d5816b1f4a40ac8b690c30c3e0784733881f0abe0c6c9f381ad1b8505ae1908f9f285650c45d5839d02d61b3c2108493073a0e342d983210d16174c6ce86110c3e399c2af81770a6d3676040860b1b3a4ca47738aa503d626ea994ca9f03d626d2773c6811dcd367672c942306260cc46148d9d0db63652773c61d26851086773941482d70c840bf8f9f28562eaca1893230d160fb41ce8371204616cc2e98f5b0c2208cc861816b106e1ecc210824b068105ae0b584bf02260c4c6cd416ba046063c0b5816d2042504ca0f93e4a6474ca4a044bab86e20c84a159431204620b441786810d7e4c8c1f6902b0c3e399c2af93e717561c44a1ac61d16954c8e3e68b4b16a22d242a39322a653501c05d80b9048200847409329278150c6a189022a8671b5c31f86111e12045c8db54159b665052a18c835100228cc5188bef147149b6353926ca82f16cca0885d5009a4ab2a09c081282d4ab6a0992ac943b0c7450e542f936a15244db542b9f3e05fca17942b2056190421b542f9f3e1a2ca15902b1eb638dca08542d857e44da57bca9b23162bdaa15c5f320b54f9641b87b3105a1e549f29429940e4acc50e5427815202cc15e542585ee4ce418953b9955a29044e181eb2771508e9e99136a5bf05b496f5137893244da7abcf570a71361e05d8d86a8433c24308541f83c206b2a0cc289051e1842a06c5b3283250441b78643255a184400b90a5851209027cfc55d0ab6154436683211f3e35be6b790a4a6af02ac9ab50a59ab6501ca084ff9854608c2755c0b71d553e7ea0c8db29dfb4f748444ee79e1250226d9c5b30baa190c815861106c20a242028d87815e0af2190c1c30e060c5c3458e53064135fe01b8f9e86431c0c18b868b0dae0c5c0bf81bf036a0c8415b826d0e060adc782823b1ab602f2190d40d0aba154419087031adf4fe46ad9406864306eca068f7b02f206140da835106924fec19d8ff9214a148c6bf82d71b0e36cc6b783211b8135fe77381331a52361c6d68db31ade37046bf81371df9356e31592a920552f666ad8dcf1b8e429c20b8bd897b7356c6e78dc7214e105c5ed541d834e03cc099541b815a02ec2448650a83342942d986430c213fe60108ff8a81b1c0c18b868b281a1b5aa0bc361004d50561b092a9080950362ae855102fe0c5ca02940d2821504e1b085d4a82340ac2d993cb281f005c01292aca81b0dbc2d99409255a101400b940b81760902a04c5b30c221854315940786de1012a02c2b704e130d62768930983730d460d417f82fe0624a01c703062e464a9fac36d08092cbe59784f727e14d663cb82cea67734a46dc82291b5949160c393b2a3b31a1c9224f0ba65a433a190c27f0641375e14b821c82ff3c2c9fa8dd70be61a2c8ec933b20b612640bf533b808e4cea8eccdd70be63c2c8ec93590ba905fe2a8853b086605fc7c053598cee15449ac940188b20ed29ffc2ff061505a60b481a101f94ff677a8ee4a7f72f344af4f0ba3b24fd46eb868b0b66175402393f927f6157478553e5a51e3be44d34f0b9e164f9430853fb813602bc20253f98b6640ac30a81d5279547669fa8dd723b1378e201902a9b871a3c7728de31b854fd62d993f4a7ef05ac29b53f59bae175413093b6a7e71a2c7ad902aa7e32c5458c84ed16394fbe4e5856313914fb635493d30cf94fae0168060a7cb061c7ad4421905a1f349f289b5137618742a38420a7cb20b43c182a327ca094c30e8a9ea7d34f3c4d35207a78e2d5a8b6d3cb205537a69038d1522da362261ecc1b17a62bd45018c3d0d0e37a29f3c493277d4f960f582a3049d4f8e0f5822ca7c32f34615cb7d18562e3a5e6cbcd16ee13dc5ad53df96ee47745c053dd815a02ac19a41ad8d564ce418981ac89a707ac4e044cd899a134c0ec53cb8c2a18b41204f5f94b613b452b4dd79bae3d7c21493caa7b744e49e9c2c727a54f6652e8a8309d629ca9ebc499277d3d7e6eb868b205618fc9e5855d1ebd29f6541856314f94f569248a3ea797033c85f5207a40e4f2a9dbd3b70c214f4e1648026a7a3113c24453cf863a26c29ddc299043946be02b91aea6b305d429b4c298d1e1abc41588351bc220049128afb16022be45f7c54717dd06b617d81ad05ed2fbe231859292bf2fbc4af935918514eb60b6853a835b0a4c0d68334a667053c89582f4a63f1ad441a880116e6)) (q (ReplayFast.packedGroup 6 0x32c1a0517f87da183a804c55b201145b62ad811325fd390e2ad8e42a25b151427687fea21b4a0c9e28e38a1e319e433882faa1930f7c264505d8c5240aa323c6cf0c8e09c2826c195245140fe04c91d6a04b156c9b8500d818646d26dbc6f31b6d25ce2a589729fbf154496f4fc58d7e3c227cfc54d20b93c6e343929086db0db48f5420980ae08223b1c6830ec53b0602a8ec09e170c5c78d4ea9877600c40304e858ed61c8402f8005041939fe03a8ea89c6f1a0c9754e1d8d0a41326f1c6832191370e15a82af017936ee2a187108bbf154c2ef4db78d361ba414d92369b6700fc0354d9d8a421af26b7cef50d6118ce319900c8aef15dc8ae4c29851e42aa5fcc329064e02f25edc08d24b12cd6021806e965f01ec04084388a7701f4040853a961704c473f495f82620bea28dc67b20750f160478436819b033404d417f8aa205fa190c54125ad05fe9df853b0af606ac05e416b965e2cd2045c5f302d60c6434593b302fe0c840b5831901160f145858bd303ea07dc2ad868b0a36257c6ed84c30dae192c13690c317b6068c8104bdb89b20bd2585c55b0626044c0af84ca92bf05ac18c83c517a607d4190808b0a3607dc2ad868b1bb61324261810f004e0b2c2da84d70cf90f160b58319011605fc2ad83c48a37156c9928113264d0f16345923a811717cc0b5831902fe022c2ae83c517f106b60569254811705ac0bf83190a36022c34586d70c9609b4861832102fe05ac18c8bf9062609b434581f700de4ecc9e08f01264e148c36b81f50c7e174c8158d6f1bc6009c96f816d0abe06940c7902101de06b44af8bcd16162f6a4afc52312bd2c2e2918313179a212c614933b214e4f3c5854d6f880a008c6add08d187b063c5ecc19f1d01257e4af8bd8878b157418c85d3078930ae1648e80983736941138d228a37146c0b5855d063205fc34585b3276e08ec36b807f25023036239903e8a3705ac18c808b0a352fe6138868b1f892f4e2d985d48e271c4c99c408b864215440b5808b20b640aa53ed34f24dd05ae2f9816a884313ec5fe416b88421c04190817f02d611fc6af8e0f1c2e4abc0e081b7017a174425cc62d283219420b5c42102d613a434584b9276629f40c19048975718b43084a7d8642303421044b988423e7c25c868b2766280e0bb89738ade404225cc4210e0212e240fd2e715ae150c56444b9a81a35ba210c42102d613a47cf817f09720e6421c843b0996130c04081170cee376c81a81d50c82184225cc4211f3e05ac61584e9179a0e647ef442182d610845f88b9d26422e42210c16b09d23e7c21084b920ba4f8225cc42102d613a425c904903063e7c28dd05b27e512e6742905b2821108621085b31b3a1752210c32102d63e7c21086cf09d21a2c2d994091b3a430c6d994151ade40ac8b6839d0c3e190453e9037249212ec08990bb062601bc3558de91b864fba210c3211f3e1a2c2d994091b3a1b5c31f902b0842501ca07940a878b1a2c931416b82d605fc25c83c508fe0e6470743c589720c841e2816b1f3e303428d8313103e0e745d5806f151a280c5fc8af512e607ac2e98d14903f124c345881f2765146e089851a975712e4190816b181a0f1434585b317a617549fc92fb06de2eaa5e9c68b071a0e745d5d0f10d6a20b43ca9423277112e61e2816b02fe12e423f8e0f1c2e0dc41ff8b9d0d6a4f3441644b9878a05ac190940d175612e460d4bab987a3a1425c8bd3151a280c1518db7175636ea61ec4b917a62a345018af5054607ac6c68d931757143c18944b9948247645b98aad16fe270c30e854917550f160b58f9f02fe12e41e2847f073210ea1e2c4b902d61a2c9d98f9f0642303424983c506e2207e0c184c8878b12e4190816b181a0f1461e8a3f25f607e40eb93f906de2aac97d90f10b661a2c5ab89c1103e44dc9e34c3d8b661a2c2ea838d073a28fc5558b5721e2270440f9423278d207e0f582a322fe508c58343c589720c840b58c0d21e216cc1e285d515ee4beca1043c589720e741c6832102d61a2c60690f10b660f1457b881f20552bde3158f0a903f207c200868f0d5e20dc3d990f10e0244b478592ed0ca1207e54d868f0d5e20b43ca89b103d60b3ca168af6878b28bc878870112f228c461e83c5284628721e2c68f0d5e20dc3d988330f7e207c19e861f053e08ac328845f078930f634786af105a1e548789423285130362d987012812367403f85d51b6650546ad8f0b205512e60b5817f181a12e4434c47f1c1d12e60b591d9064212e49968869187a3b9441b87b31c3a48c430e8ef9136930f661e9435246121a651a8a3306ea28c225cd1d9097247644348a3e9c3b3b9441b87b31c6d30360b5817f181a11fc70b83f9221a1c047858e1d0ca13c2e316900a9c3b11fc70b83f9221a16cca0c900a981b0dc40b585b306423a14a0b9411255a010c8ec84b9181a21a655586bf16fa2dc44e0861d0a9207ac38888691e1530365398a19131629740de8313122a01740818d108973408c41b87b30972303470e8e379df250ba70ed2310c3a2a7c30e9023105a1e545b49329204a0b3a606cc0d187b2d342a48b4a981b408c4168795246218745d48ab1138a409498e44b9a04620b43ee8a351466152425c8a07020606f4482416b8be605aa5d5c1eb200105ae2d9816b0baa2eac82d8e369757) (q (ReplayFast.packedGroup 6 0x1c6c741820f0423038c091420f993e193464b41d1841e084c10881d104523e624e9c28519ca193468347e7996e1934656420f8396089c10745018d1a513c344868b0c0a17942f585d7059a056c09a8c5718b631ac63180e3050a14047b8830b009e0b5c62c812303963e5a237c4e90cda19a434483b70d1618142f5815b09ce116407f8371095a0ef41dc8c5b18ca0374244864d18ba11bc62c81fb241a40fc04c8afc8a03056c344868d06020d1c0b582d918c111be344868d2842089427b89ec870713a407f86d302c203548a18e0b00da32bc009804319d212b492892ee82130b340978249059a05340a58c5f005a0684a27813501fe06e44ea89d9070633b4064810928a211ba1c1c2cd026a05340a58c5f005a27644ea81b90342513c2748f410176274c08480c721890426166814d0296317c01681350e82018400680e50e3a1c8465387b91d3e1f9c0ba837f070604242808c750c323e2c41849d38d161a243468ce907b648b45ef92af13a5276662f868b0d121a341db83bf077a18146768ce9241219341d98f7124c6013c6f449d5859a06e40a6814b18be00b40d0944f026a03fc34586890d1a12b467489d908de0edc27883bf245a0e7c62089f919da11cc957446f99d2275467680c900c21c943ec846d087a11b42378441087e101c6758cf293ab33a427486890d1a3d041ed80bb245a2754957943493b3053467481b9034213a434586890d1a13ac276945119da3d041ed80bb245a48f44ec92af83de4abaa28c14d0b1a1384679544f837a0b32862c64d19ad3e6e34990c52565284e4ce8ae903da284a4fbc04f1f360e924c2c98513ee29faa26c5cb25e3198c16752efa5e21a2c34692ef13014bc6345868d25e113fe27f80609c171a2c02081ff03aa07ec36991431c1609b2977c1ef14dd0b3697782cca8431a2c3468c2713d207bc56c52ef81aa2bb61ec8070859b0b3457684f509f604f4344868d18be0c4c7bdc1c316ed2bb609e8f7b15da1a343448b7c9ef71a2c344868d0386508418984ad18be27b456f8c2f1ef64bbaa10c68903860c4c6748c5f0382479a166c2cd0d1224ea957c68b0d1a33a465781fb241a013c0ff8025074e4abc1d242cd92320b343468930859b13c4496944d289e129425682cd0bf65082a27c4ad0d12070c1899442a89b1a2c49b47638c363e2a166c5a90d221ac43b1882d059a201c2e54cfd877a0efc67e4ce5850a09dc672544b84ee0832904c5d7285617942f58049009e33d46618c75195e45a4060920895fb1b4c368818f0a662bf2675cceb0da21a2c369868d06c2455c1d38533269551261e58c62a88f06648e354458b524372a21c3cb19d151060648ea8a87f07549564bab8cd62eaaa1ec6331e4d35be3498d6ea87716148ae4f41a8523d02a1cc6890d1a48b434593d903e250de617923d188150b6278942ca86b1a2c344868d28672fac91e8bdea86319aca17c07f01021852a16c4f7184d50ae345868d1ed52bb634484ef02062bb2a14c6690cda06940d084e6a84313b427a8968a83f19a4336812d034a139aa0bc39f18c5505635482fea76b16e430853678d324d9a775ceeb27c541162dc86370c21394e34683191ca53e2e0f8917c9bb34ed46ec4e33a08a407a4b5c0171f1523fe719903690bf17cc4b388ff0bf225ac42f891f282307bc8be485f8be6259c42f861b0c32243c4aa85b90c6e4f9491b86f5227a39e41fc81b1210a3ccc7274c2988ba30a2a07c6372579503635185870dd9411e1ba85490c32411aa05c49927e90a9e9bf822b054d5026346854d0dad46462b19190a80f1b5413652d78ab64b5a066c03d01994fce51d8a0703de25e2813c491204d4fbe6b285530a0638ce02684c2899b16e426640c38496030c7194fe788fe3f9a9f2c6271fe14f86060806295e30374239912a93471564265485590aa22f24c5c9ff134607c44c54a2983d607b457841f383e62a540f58a2883e707bc0f68a04806b00d412581f320194dfe017937ea7ab00bc03053cf84523a129e6c01f07454f1e0748166a78b18ec11f8610a77f42ec12053b988aa455a9dbc1db0bcd0d961b283a2a75742ec72042a79d920a9a2f1c5e30cf94dfe115805e89ff1c843f384fea6e300ac030534f802a008c1d1534d8886092c9bf53438f7a1cc21f3c0d907cd4cee18c8788a64303540d081c69897076c148821a987f00fc08c4c2d81aa071a385cc3f185a13b462542e185c24c8402a870aa65b0ffc7fb531385320882902c54d240945f6989865522f94c4e98986b0a653031c8bd8062a64710fc2344201809e080290dc55309061c0490d50cb8d06432c32a86531c414c8616e82e10332048298fc6a30dd215f497fc45508094bae33d867509cd4b9e973890f09da242a541ca73150613bc48a52e789f613d453647f38ad2059c3ad87f2a5bf156421d52d79bb6130a315d2a90c56183a76dc4811db5214e40a8852a55f11ec79988c1231a026418c839304e2075401352ad809e504a948c57d27ad3b160cf807d01ba3b12756c1a31d591cde0298736a4c717ac78e52598336471a7e7c3bd081e3f3a0f1c24103c6183a3a0c02d0e810d0e1a583430dad49562d98610a477399432852378c5218428ffc54d23fd307618d8c1ca46b031c03152318e420182914c5470c324c028f5c5452469475e2a38816a36b) (ReplayFast.packedGroup 6 0x118434482b7062605340af830b05ae04d4095825d197a042466a8ca1039a038c911811f0e963b4412e8cd50cd60ac4121922719f248dc75644618256097415c82b1056e060423092090ebe32640ba908f194d1d7e668807b00a63d3c0d0843d278211dc0ba943d19da329c19a80c901ca3ac2230c1350256060412e807b197a0ae415882b7048633440e68c8902ea06cc653810901ca33bc0a7846119ce489c3af8fac88c332646538cd10cd219bc197833505ae0bec36c8eb91e621d44319843d0fee3e0c67a412b856e04ac63a90db02be1184636810918f111863448f02825704ac9918461019204ac3698cbd005e1a2415b8243026a0c4c86d80850e563b5c0318227198617ac81a44618d120adc23081350626193467644618256090c23047658892200a230c83125dd04ae65e868b0d12090c1db864d0c8618142eb812b18ee341c23085eb19951186060802f044e1d9c8b4412b8d121a2c1db86050c8632f4034868d056e03241dd83bf0eca04ac230813506264abc67793c92412136409b8c9888c31a2434586051e2217ac3448cc323823332095c3bf07760edc345868d04861c6c38e87f10e522084203846308c210341cf8cfb19fe114c70384d10256149468081910ad11d962eb90db18fa04d42f58c73044e3c443b29168a7ff013c1d352af8d124aba208c0c108214c8e1218830a5df193463b50db8d120c4c63a4cbda1b632f2957c31319d1436e12c92ae997b4bbc15b824318e2436c9778c71018201cc369826f00a61b4434586890d1a0ae414f8243076e181432686430fce32f41dd844319660e7c2f58407086e32ac4108453050a1c9c79b819110054bbe12e92af8c8619ac308528586b649c6204922f247b1f4c3e283f0a1b720c434490daa45f102499150db826a4a127e7c0311f9d04ae34586d305723ccc79b807b21b501a634482b7025601a4085831280d304ac034922f0182060463a522f803648bc799812b00d21a2c9068caf005e0ae415b824300460054085843d0d161a340c081c718ea162c23b808519da1cc43ec846d076e0eec1d28ce8a45f01a4345920d195e00bc09580eb1932006c01086690cde0ac412180b9215e060417c8ce718ea086c060808519861cac11382d90ed2480a095c01b0cde19b415c82b1025605a405e412b856e1a249178313025648f46774eb19d62339a917d22f0cde19b40b4522fa45e006c799923d87aa1a2434583b30c0948be09a812b00d20164345920d01c20adc65c802f1cfa0b5c09481611942488c08f8e290e4248bc03080c90c9a3412917c06900460054345868d076e0e943268cff07763412911c2d7014602740cc8fdb19f20ba46664e7d8d1248ba095c01b0cd219b415b84e902124824a0f812b1cfa3cca904c689062632227e5c0c91f9546260848c8880d300549118068a2bf05548c44069856e0ae4158801500d2437c09480210cd219bc8af85fb043a0bec8f4c15f02aa46e66339189821231528afc01500d2437c34586890c0a04a400d86690cde17ac17f83b3215d437e344830b18bd01a60348fa2a18b3bdc2345035a18643041374fa5862640ea7d1c6890626317a7ccc59f0a453e5e024942a9f070a04311459d8b3a3c02218c0d308624f427abc31d16013c4e2c480b101793a0e18e8af89c17264c4bd89cc9ad3187412a4ceb8d7e2d9a100c3a5004a0802672c017004a0e922f4c4910bd133662ac8399165d331603d807f1f4d215642a9224816302d4058808100fa3d5a64ac08100fe457a637c1371ad131ae0f792711dc931860128023059531062ad831722752eae2ac8399237240d257ec6c728212bc603f80811f4916de2db81f5206927e62be8f7693b3430c8f4861093ab3bfc41043838a16308a166c3f90c1d083e33586cb075a12e405e41d1803a01fc009807b21be219a084c2cd09d203fc084838303a20f640b041d18706042427480ff03a250a41d6820e8a03201c237d1890cc6172a0e8c383075a0742108c61922f90746166815b0706042409a84e90cd21b2c336942909ce0f2c1e8865103a2512462b84ad0072038c1088c611f46511a108cc650abe1b44344868d06360a6c3738f2d18a610ec20b8c011096300a0e8c38309d204243368669075e1b2c1e886510796139ca1481d1059a04d4016876b00c21c6c3a489d508de0b5c28082e905363cb410886d108761a3464f8c95193631bc11484ad082e2772280c2cd0cd219bc17f829903724502237c2cd026a1a24185931306760d1c280846e93ab0b3409a8c9701c6511c0918cd905ae274e1a38f828ed703240638cde8a031c6c39187490e1e511c64f8c95192e03241148f1288df336466280c704523a0c13b871e87070424a2782cd09d203fc33486890d1a19b4916942909ce11641c1820f0d121a2c36586050bd6179432880dd091213a406e868928623d0433781bb06164ce45788baa841f1b4436980db264a19a43378689215e0d4479893fe83a30b3408483b70d12513c346922d09d250a4334866d09ce11641c1868b0da618142f5846f0a020efc0e88ccb198e0374244864d1ee210bc02782711956261427592ee83a30b340dd8109076e0b34344944f0d1a48b427494290cd219b42738459070611bc28083bf0d1618142f285eb0bae04d43378ba306160b5c99c831b13a607443b58eb51c52))))) (q (q (q (ReplayFast.packedGroup 6 0xad469d83f501e634dc22c845308b635340cb83f287eb42746a491c120e634321f9cd47087a01d414080570e7a1f2c81583f30a4e11646a643f3887a008c00a83f507e60d6c2038d4507960e8a271c83b0bda515c0798d37056a34ec07a80f728b2015c63684e30cfa18243bc45ed9076515c0798d37056a34ec07a80f728b217b475080e11a9a516c8a78d46a8b734dc02b860b0ef31de469e545998da13846a684451a8e329e3038ca68bdb20eca2b80f31a6e065415a8d3b00ae01d407b80f50502008c7a3906918da11042f692ef22c1515e00d81a9017e427405e84511a9120ee00d81a9107602fc84e80bd089a352241dcd4f01e634dc0ca82b51a76015c03a828128ae51547a387f501e634dc0ca8023003606a427084d91a9a352c36d883b216214942938d491a8e3f842388e06a8af1a9c07b80f518da16e433e545581ea03cc2248e351a990ad68cf82b49d5b31b42f1c6a70bc50ad6010821a85030ad4139802104360ad47568d4f050e0a02756c2b504e600842f342b59a7609dc69f81a9003609cc75682831a8602f413e8d3d050a353c0108c6d1c82182415a8dcd065d3ab669d82771a7e0a0c6a182731d5a0a1431e8d4e9efb06747be82eb1a8540d61db858d08821f648d64f199e3246b2525c19b032e067469a8d371a86292c09a9034949700c441fc58d149509ae029858d0882427440187d1107e09ac2038e070a4a029aa29c1df03b6184291ec44308be351c0a9826b06b648f2792c443088e35247928d46a89f110c1438ecca6ff350c0ce8d4d01b64dfa859c0571a7a01dc6a1871b1dae200c8598d4d1a824dfe6a181991a6a065469b80f3035205341a881c70ade3a027b6c229246909ae84e845f1a8e054c21f8466835f17ac69d41a98c4a3db41db937f1a9242741358d3b01720efc1dd8d4b1a8a3c7426885d70bca13646a68d4f1a6a513c0d78285276a39fc6a181a91a6d51467548d449edb4dfc6a48f6d088206946a64f6da6fe352484e8f6d04d634ec0c891c10342067c0d18d0d1a6a34dc83f8d4300ea0a0c16c8f351d8208a40d792231a7d427606486249edb18942eb937f1a9209ac69d8057032202e4a288f6d076a416c1af8d4700f24274399545184d634ec14194509edb175c05c83d51eda413678e8d449edb41349bf8d4904d634ec02b819100623aa47b6871b040e1d244018075000e34dc08f81a71a69480e16c9202a6ff18949bf94518346350aa27c449088a353c6a3836723ed4dfea28937f035e4fde3208d4ea6ff09ac69d937f04524aba9bfc26b1a7606448cd9073818e4aba7b6d04d04d634ec02b81911d2e01d469b81a703523ca46a14f4d818e1892747c0c726fd18968e08d0c84d706848e0826a850346246a1426b84d6353c69a86251a1909aea2781d303b60a043218d3d1a7234fc1358f4c850347046868281035e353c7a893f68503064405b8d0d0bd63a3c10e90c3044234e49fb8d3d05ae08ac8398d4f00ee0a0469f8d350c9a35247b680c9033e41fc7605451834234d2a27c0b70bcd4fde69c822b27ed41360d09098835f06bc0d0819f034634d469b8d430c4a34ec8268838835f1124a248d4d035e4262a24c449287b13446a6462580aa1894826c0c701921e9e9138d3e8c4b068c6a18287034a353436d8449033e34dc03a8191016e3d1c39e87a70f5618942eb822121860b5c8268d3ca86b312c03b8d3ca863032439b542b81b634fa7a7c0db1e9d508621f835b07e147061ec91c0a83f0da41da53f78c8634fa8e0c0d5238120666a784430196175c13980bb075e206469a805503324ed469d82911a7a42e49dbc7f70c414ed60cc805505b2397c76687090ed2002c1094e5f800e002472f481987622062991c2330c764ed27b6cc6d088233ec6a642a7826634d2122c275048a3db415352ef87a2352275dcd411d7634e2973c4d11a954abe3268d3ea44f19346a45073844e35041768d3a86c70d8c83952238c86353a904c27304ea09dc13d8d3d1a764edc6a75207834647ba8f9c3511a8147a60648062a38301c40ad8d40a35b032c2364f59848a3d628cfc2ed1a811e061408780a3130ba46a050db80ee46b2847d0711a6d208e13b80570406208c0e481cf0486390469e50759a6a41a62708d4ca06b47cc6a04f299a6a42647944fad834a467a7c1c22b1a713df60c88f61029a03cc69b81951a860d1c83a909690330a1c22183b509c213642eb8d4d1a961b6c0ce862521621fd440c4f4b879647da798d32f20d24c72788c6f5017a18cc7a5915c9e072444768c61d12ad3ae630d861914d1242630c89089d6313d427d8c2697772f242768bba9ae72d4c18e8b029a0f2d5418e8b04943b28bc50e8a4099f7136c26f81dc99ab17c49894cd1a40e2e7265ecddd16892a365468a8509da29d2528c57f18e5292e2208fca948f291c52584ed14a12a0e9738a82994f139433e4c81a7a640ea63ec44108d131de35584e698e715449fb4c3f8dea50323f8c55d0865054e0a98d73081e35220a9c4170812351a095c0c91efa48ba034c2b7025601a47d191e90256317c034c689056e01a40ad831280d301a47798cee80d34624034868d02a630fa3b3d18919dd1ce634587388ebf0424677446180320ed20b2ccb90212320a095c4610d120adc189814d02aa04d4095875f18fe05d40b28c808ebf) (ReplayFast.packedGroup 6 0x353c2f38d3b0bae054c82d8d47088e01e414291c11a1a014c0d48c6d213a18241448f37057a116412c825b0c96353469c86d7044e00bc3128d4b0b363a5c09a91ee8b37066c69a859b22b518961df858d1f9247a2304c6430bae054c82d86128bdb111c1dd928482a70edc2f38d3b23e6190c6a7828503520f441ea83cb1a9235142f68f3702a634f46a6807704d5054e0d48f37238234340188d49213a179c69d844302a6020405e84e1051a4264859806082a73524221909d238234340d48d4702a648f41ad858b07e21f1c0e38ed7026a3aa22f6c45908a635346a3807904d70f2c6a283d51a960edc8e08d0d149609aa2f3c5d705160bf22f0c135026507760ee821c85fb0bf422d84e3a8a61e4217ec0db03524502092c1a908b2049414580db22810496268845918da34fc2708cfb1a6a426417e871b0e92087c10e82d7052e04940cc8d4288d308aca15435389d2027c09a90991dc235021a6c22904ee3d3404f81a91dae1da4032856d026a426416b813285033d3423642239a8a00c41df82290256351c39287d90e361d241df84e90452027c229905b1e3a351481a8d4d09c234d484c822302423eb483f4223814a064c1f98d36835f34d40cc8f2882470f4482d8fe106d6183a07dc3bd1c06351207bc35f1e95038604f801d0026007c2f283d11c49027e8e08d0d0446175c09182d701ee34d41408023003631b40708d3b05b2350c6a0809f013a066c0c9811d1a9a34dc22c834701f203ec83890af1a7a34fc0e78229041a3ad438d84e300c9027e07b8d350246038469d8d4105b2350c8e08d0d013e088c2eb82d7050206a40d7834d1f7e34fa1a6c2811e9a027c11185d72382343411490db1a7a03dc69a812305b2350c16b8823069a01d419d908e869b3d3441182ad0012469c3c741af851a0a4c69f8d3d1e9a08a486d40e18bd6088a04fc62502460b5c07b8d35004206a4070809f213251246a08d4f211634ec16c8d43053641e2070c2230bd6179469d8d4f0452110c3d3409f813e029411185d701ee34d414080e1024238a474281ae856b350c8428d3c8447008c11183b525de008c11183b5076e03dc69a845f213a0d346a684d106a6343484c82b5014a064c69b83cb1a8a3aa439287d908d2101c8a5815287e700c484e812b08d2351c203914a856b008c1a68d4d09a203dc1a98d0d2132427469a80e102420ad471484430e42353c7548f4b1a890d4e01182230bd90d3684e80f71a6a066c2208625056b008c11183b5076e03dc69a828101c20ad40908ea71c52000491842b58046088c1da80f70bcd088e09182d701ee34d414080e1004202ec057843d08b2114c22682231a9a351c6a48d3b033601e484e82d91a8635047538135212d048e07b8d3505020384091843d08b2114c2268d4d1a8e35240cd8079213a1c22091c01507e60ad46a4812325163432091c5e11a7e0ad46a4802307e612741da80f71a6a03840d48c6d024613446a6819b024e38a430481351a820b8c2cf8ed509120d341a98df28c133d342eb80f71a6a0a0463693cf1a76178c2f880f91a9e34dc2248e7e8247178469f8f4d00460fcc1da85d7093a38b407b828109ce42640918e29279e06ba2f0c2b51a92008c1f983b50352037c79b84cc856b008c1f983b50bae03dc140909d0bc235342688d4b23823434304812321320efc69f87511c520ad474e87211a76018400282128c1317846a684d11a9603dc14081230ea238a484c8e9d077e1c8417e856d1a75178684e802307e60ed42eb849d01ee34d414080e118da066c220870900ea397c69b8d3b01f2178a1f9c0f707e638a439091c11a1a178469d82b51a7e0f446a482fd0bcf0f5484c42fd9e9a3aa49318d44856b00840d482fd05160ad22f0d1c11a1a0fcc71487210ea23a741db82810ada178469f809f05f9178607b83d507a20f2c84c94511a9115b61148f6d000a082a1f9c0f71a6a0fcc0cd8d4d23823434091c0f71a6a0384268909902450fce07b8d3501c2049a17ec0f71a6a015414080e100460bf4145828d051234ec6a18d3d033201dc4248ecd213a35241e883b50bae451c3a7914885fb006c0d48f2a856b3c942f38d4e81ef0a040708c6d01e603d407b8d3700ea0ad41f982fd1a9e0a3c14c8d3f1a763d3402b84e11a9a329c6a3914f088a3aca17ec0f701ea31b42f082b50ada34fc1458d3b00ae0fcc0798d3700ea0a0417e94550e6a42746a480bb00460f441da42fd856a15b469f82891a7a0a2c69d81cf05020bf22b6c56d1a76350407a80f700420bb4756821e8adb0ad405680150ada08a47a18d0c8adb3d342708d4d089215b431245ed87b20ed22b6c3f301e634dc03a8281056a02ec07b80f5004631b41fa84e3876e389a1facf350e6e175c018904c87e703cc1f98d36856b03cc69b82b507e7065c83442b5803606a41f980bd05c615b46a78f4f1a7e110c1fa80bf09c6350c15a8d3b01e634dc03a882307e603cc69b807501ea0a0401185d7076a136471a83b71e3a0f441ec8d4b1a9a35146a4826b1a1915b60d484e31a8615b409883388adb006c0d483f3017a02fc2718d43056a34ec02b80f31a6e01d407b80f5050231b436c86e50dce19f46a681970c0e351c22285271e8e1fd42b643f580360fcc2718d43056a34ec07b80f5004631b471383d91a1a08a48578d3e87e7)) (q (ReplayFast.packedGroup 6 0x4704686822b03b634ec16c886283b750d406fcd4301be076c69d41cf839e35120edc21300ee34f40ed8005015a1e42109c0e11a6a066400280bf015a4704686805310061c6c1018153039e34fc6a280fb04563afc69c420385c600120e7c005015e498a0a9c0db0009037e16b80e11a6a350c0cc8005017e02bc8e08d0d00a6054c8cd8fdb045234e469f80df1a92073c4018ecd1d821c6c3b4800b1d52084c6a285d71e39073e00280df1a92038469a80bf2382343403b80071a7a047c9008e291a8a1c847544153a382343400280e11a6a426409a820505ea350c05f809f035220e49da8d370bae3a040df855109a244cc288831281c3001406d84d91a964704686800501c20efc17140e189c2353426c8d4b2382343469f80e11a76001405f834d0faa054c6a484410b1a11b20a9c0dd0009038604f81a901c2467c09940e1800a02b4636812f09ba13948a84005839e001422c82891a9900160028d49238234340a9826b1a7608a47a681a90406350c8428d3d01c2175c7658eb50e36088c26c8d4b06a63e22111c1a90406350c8428d3d01c2073c69a81931a6e01f499180bc81c3073c0028d49238234340a9826b1a7608a47a680e11a6a066c6a684d11a9642641df80651e3a088a070c0051a9203841358d3b02a6470468684d909c2352c6a683bf0b1a0d343ea828084070a740e7c0051a9203840a9826b1a7609dc8e08d0d04523d3404f81a9039e34f41018d4500620eec07d87370e3601e40048eb51a8e082c22982d7210a350c16c8d411ec234d2101c1cf1a7a01fc0028d4901c2054c1358d3b04ee47046868f4d00a606a41af82031d9a01e46a38453210a02f46a18295103201e46a384531e39080e0e78d3d00fe00146a481530352080c11c83b5210a02f46a18295103108e68e08d0d00a6054c7a6826b1a7609dc2298d47045211646a690b50f160ab419d81cf1a7a06a411c8d43051e1b64810428f82a609ac69d82771e9a4704686805301c2114c6a380790e7a1eac22d86231a9d08e60a9826b1a7609dc7a691c11a1a014c07084531a8e01e439e87f9045211646a690b50f1600146a4845b1a9e0ab419d86db216215ac6a08d4b0b16057c9e041cf81c2054c1358d3b04ee47046868f4d00a6073c85c877f0471080e8e08d0d02a609ac69d8229000a352476b80fb1a8a0edc1e4834c81f700c41dd91e8800b190422691c11a1a054c1358d3b04523d340d48005054e421469e80fb0bae380c6a2803104061f1c76b876900be047474d420387a2113407d85d7076a0d6414c8d47000a038463683f1080e3e4c2cb8d4d032e34dc0bb85a281f7353c22681a9000a0a9c8428d3d04d634ec070815304ee470468682290ede3b2a002c2991a8e01e422680e102a609ac69d8277238234341148f4d035203ec86d8005056903ee0a9826b1a7609dc7a682991a8e01e48e08d0d00a603846a78ffb0f16113411483f50352175c70180fb1a8a352c018828f1d2d0016070815304d634ec13b91c11a1a08a47a68053013e06a41018845000a0b5c16c8e970bc234d2153cd43053b06640ce907485330a642eb83af04d606a47638153053e353c153829d1a860d9c040844d01c234ec13b8f4d013e31b471693b51a6a137427090bb0de2009c01482a71a8603840a98f4d04d634ec13b93b51a6a13846a686db033a13741b3844d23823434114805318da389c17388711d2d0b9e04f81a9026a04cc1738d40854f11340d4908507a209f6266905a81c309f46a480e1068a353c2238d4705330f4482d427d854e35340a9826b1a7609dc7a691c11a1a08a413e8299035e350c221843f1a9e351c0408e18868b06a421e815304d634ec13b8f4d23823434114827d053206bc6a182fda10a1332070c2a71a9a054c1358d3b04ee3d348e08d0d045209f414c81af1a86038470c42a782a609ac69d82771e9a4704686822904fa0a640d78d430352110422484451a92353c6a3829b1d8d0a660d494491a9e13446a68441088a35246a383cf1d8e18c482d427d89c23534220844927ee352208ec2d7013e06a409a811d054d09ae13582fd1a9209f414c8d4f0176054c7a691c11a1a498c2f58d4520b617b46a3426b84fa09cc1488d3d05fa352403b91c11a1a17ac13581251a990bf61e8827d05220a642f58fe120b60dac30b428f826a09ec76c8ed48513179c6a0427d89c617ac0d4845b2281054e69f81531a760a2c2f582fc82a74abc6a48d3f035218240a98443087e353c6a3828f26ed054e69f92231a7e054c1448d3d04fa4abc6a4909d23823434029859b051234f40e78d411a7e054c052937f051a0d1432182bd1a9e090c3c04609851234f413e91c11a1a35049578d49213a34fc0a98053087a116422d8d4d1a9e166c2f3cf7d033634d22cdc0771ac10a268e08d0d0b3635041138d391a7e0d44144459ba55e352484e8d3f02a606a46a085e71e6e166c21e845908a6116c69c8d4d1a8e353c0e5807922d20a1474e86e70405179e6a092af1a92427469f81532382343402981a91a7a01dc13e8ecb0ed23a742f38609017a10f422c8e6b1a9a1b9e7be914d1a6918260408fab10d9179e69e8077213a47046868053051e0a346a78d4326fe513a2cdd2af1a9234fc8e08d0d03523cdc90084531a8a351c095c031077604aa144c28922e5054e91391f30c86) (ReplayFast.packedGroup 6 0x3106620808a8b0316048ae4cfb8ab64882653d3010d5e196c89f4c6d86324152630c49322d9292e90992dd1df1275e18c905893a7152496a49d18d0248fa4adc4f1267921b62d493668017114400548638d46403a424c5a92261211638092d884371a3410d483b89e2411a41cc5712579049618a87030249208e1cf83a50092385a061c225018520660ad80708ff705fc2008a5101791fe6341868517bd1f2e300808a8f4f156426147918b3e3c023c7ce050b491e2e06d81c68f0331841b446bd8d3e0c1428a86fb0d790be634f8e630606439c90a83250bf2135417c82f5058e4eea3bfc6f309c51de622192608edf0be417d829703b91db62838e628ea316a4105436b86d61bb23a7c491206e130c3a0c04d06be0e8a39ace5d05b91c7e3498eee8e1307bc2f346e78afa18c624c90288c2f1f7434393a51049182634386bf1ec917c601b837f2686021a2f3c687104e1b24405879d0bcd17b630d81f1100e1e542f3d2f10b91178e2d38655222218422f0c0a50cee4cb20a0c05500a605022cdc687236115ae2a292b689cb15143438e1e89c70c1428a90d089bf50444d944698bde18521f8c3f10875116e2a39304887b0c0473843f597f230fc31943f38d223a621b5c6f906ae30a4375436586ca0dac4f143f1809a4a241d243ef86f62af21b5d0bd06ca0dd44eb436593a242f21a9c62924290d362258404868b0f447c9433781ca1d02186c44507dd0bc60258ef085d31c4432d85c685cf1bec73b42e3862a502216cc62905a71a8c9c142b58ac61fea153c61504de115c8ac429d804a090414a91f0853307bc0ed82d4851f1a8434d860485130ffc7de42818b820292135c04100dd095e12b85c8848b06c473c4239900e1e5416985c884471c046f3421b8e024182109cae5133628449098ae6841b18b47d4420b86f64792104c65b1bd9080e24890370986045408683b127a647f20edd1010b95073e0408455215106be23c8e0e835335f46b681371a4d054e4a8895509da256a092c2b706ad047e6988d330db634b208ed02b06ca183a07dc509206d03860748f0e81bf0c7499740a587fe1852050c0271bb60e2c8ef409f8ab602541cd843880cb19c417b400b853642b2004d1850579001e01f8fd8800b0124a09400387f23fc2000c001000a036c9048d3e8003038400280bf23823434000800900060b8c2208443000e35346a78d3b09a206bc6a089d31a85000e0058d3f238234341148d3b001634fc8e08d0d00063e0a005c001000a02b40d48f252445002600280db00020b5c0048d3b040611046a680a501c234d400280bf2382343469f82290eda134484c4009800a0b8c003d1c11a1a11042218d4d1a9e17c40924003800a02b475f40018016002469d8001231200148e08d0d1d2a11a469c4001801234ec0058001026a35041748f788003000400580091a76000c178800505c6038469a819b1a9a47046868c6d024a136c2f14003800a00040708d35032634dc00580091a76054c69f80bf015a470468681a9000634f41228eba800706fc83840018016002469d800101c234d400280bf238234340298e97000600bc7608d3905ae084a000c0e11a6a001405f80ad2382343404f81a918da01e403a80a10002001c6a38d3700be1c6c74087490a5e047c1a18f7e8013002c6a08347238234340d480651a72072c00280bf015a002c06f80fb0e363ad410582d70012054c69f82451a7a08340708d35039e41c410481931a6d00260328d390396037c07d871b1d6a082c6a0800b000a02fc8e08d0d00a604744018347001103ee0328d3903964704686802f01be002c0708d35000a02fc0578c6d00be018c84c83b71a820b8c06d80fb1a7e351410d835f1e3a133c2eb8e2722d60cdc72f406581be00148e08d0d013e019417181db0e3603ec6a282231d3a08e403b80791a7a50fc6a34239a382343400280e11a6a426405f914d2879088e06f800501c24704686806505c6076c38d80fb1a8a013c111800b1a820d1c84c813504160b5c1864223a382343407d8d45000a02a404f81c906be009a0edc00b238234340708d3500ca35041a380df000a02fc0298c6d1d6a0024401811d0326066c74d8d371a9a34f480381791f0a4f72004c07700ea002469e8d3723a2082a032c0df000a02fc0a98d3f04460cec38f80df000a02fc8e08d0d00be019400081da8447037c00581cf03b6019439287d9000a038469a82e3033635340c98d3701be02a48e08d0d013e31b426d821b04460fcc6a24223809e0d7c01384df03b1086e00280e11a6a0b8c0cd8d4d2382086c6864065800a038469a82e30336353405f91c11a1a019410dc3bf25cd076e0a98d3f01c234d48e091af1a19073e0708d35000a02fc8e08d0d00ee01d40508d3d1a6e47443b640df800a470468682292855002e002942b01be4704686800b045608a41118d3903a634ea005c005017e4704686805301c234d46a1819903b63b343b4874d039e34ec16c82390016451a109c1d3000a02b410d41cf81c234d46a18199238234340298005017e076c401871b0426073a0edc0df1a86038469a8005015a027c03b8079001234f46a381db1a7207549568d450446084c38d8eb504723a4c69d423985b2082a111c005015a47046868229043634ea109c0052382343407d82e283b7037c0708d351a86))) (q (q (ReplayFast.packedGroup 6 0x34ec32a8657222e4792404c9d3203d1fe627a90b486432d6c5ef868906421bd43fc8dfb01f62d845ae8a310bf2150430d8b630e22202490989b2a1b744049094c23979a2d9226fcb6116ca28c430d84df15392f7e6118bdf17c6436c52b8763157943a62e29276a1b70c8476dc3190dea37ec0349105118219ac33486291cc218ac11d86511db61ba285ec319013240fc0c783ed24e542ee9f28604a16318a47934c2386422d845ae8b650a8242c4518861b18462f3485d4c2396c20c848588a310c362d742a0847f0aaa308c85dd389153942c65ae8541091a42c49678b5ea1632d742a090b11539308e2748c22a1730c5c2ae906286430c8485c869b0d121bd431490d71cc24af419386c51f823cf492050b9a1722d627e0c29303c63f049d550b996b60c845b0837b0c32152434d86292166398495e81b10d8a0a4c1978b5d16c612348ce880d0fc6477425b84e91c1a0c1454e810312591b167de86c5246d0c861908b58a167381c9f2432196c22d945ad837b0c322d745ad862921660c8281ac1bf206942d64e99274a1673c9c5e64fc18ce64fd42988fc08017002c7934823904638fa74ac6f51d2937ce5f1939d17e533ae2f7867c9153046c7b0483986f62e82362c5bf25fd03ee67580fb16921be43608e9516b903ee54e80fb16ca197c3628795059e20e40f589b290731b045ae855119d61bcc34490ad0dad1b1640880fb16ca33ac37986c116ba194c32d857d13f2503c30f85d916c503ee3608b5d19d61b1432f86530d8642cc5ad80fb092624b441c8b5f09f637cc88486af0f6603fc41691df0f9a0dc42be88a8a1671b045ae86c50cba194c36184a321662f3470286af03ca20b43ee84b106e22f4c5b0837b27122d645188099224d42ce36290b1a67e15360de892c81f71b045ae86c50d862d6c24980fb187613a480440fb8d822d745ad854d01f522a63608b5d092633ac36286c327ce40a41f68b59083a117c37a862924761bba41cc83916ca1b045ae86c5125a4cfc74d8b5a90731b045ae854b19d615c4454869b1072143400550ad863228c2854cbd905e137c63608df08f4f0e2c3d3509d8692481a84cc09913ae0ac415c855d031e401423983f9177d424e30c8dbaa11f1c0c7c1508b8e06394a62dc22518b542162b1912ca0ff494c2c850798a9640c281ec54d207941d675a871b1ed909361268f649b771b046dd4d3b8c3234ea839c6190b524ac2834c6932349418625f93c8a0b31c042418650a09b463c33b90289a3708ac68d5047809a4d2a81acbf906d50a563078615052a4efa6c6cd8d0d76364a815c6c7247130fe1968c3e87eb0fd45fc82d2a01b13b45075007881a2082509c03f00d926164c28a12a00b01f492150038d961b442d2500188a6502a7fdc31904e13f6e197927d0671354603980791aa114c6298845527e93bde21f840d08ce3bdc0444fd99bb6132224fc4a1093e009a7eac44308d93f260d285a480171bdc0054fbf808e07fa7d8c4870ca13eb635f8b9c9f57170411e861098df31bc69140fd894203f27a9c0751ea53ea6017822722c93e262d481ef0b953e169a090289f071a347d84e15a80238527bfc4f109da296a7beca2913813de693c8f71934a286e0f681ef14353d8624c84e69ebb1bac61486ec84af186c15181ed04ad3d362a4837b2556082a533ca67182a18745434a678c3618645334f4b87fe3fc27a1c5631ac11cd639a833e9dbb3b7421d4f37a1e643e279ac6c115453cae1f693e481f703fc07d4f0f892214247874f298d460d7c08a83b49e1f130c78790268f1b40343c68ece9e4b1a048d04f0f86be5002778c49101f61424086835f09853a0e7418b669dc313b487c4ed9a7a6009c2e091389a73186469c4ecd80264f3260ec7fd0f5e307419f47158e2a3a4a60ecc1d0b213b2e36a86cf0b4a157c42a4ec388ae1012760c335051a4a7a75fc27701965104114917a86671b54367844d06653aee30c87089d6f08ec3094c818cf2499a059c0b327a63202759c04f0ba63dc2756c0750a4e11140534c818d563adc6404ea9818243a2005c6ed0016308a74dce9b1ac91dbe33c876e92ab2da42768b6c884313d4210428385062f5c2778944850713ac279895484ff0a0c13f8d9e9ae735cc5cb4e9d87d2194274dc17312e53a5631489f8822b16147e0410d821a045401349d38c32274a005c0dd00153a4e2a292e08bd31a342f44e85834a3f52740c44327152f6e18b8bda9407155c5014d43879e350a73bc40928410b8e38182e29cc31bd4801400782b2001a218c595086116f62de93c49cbf03049b84e5d856e3d7272dc02b27c138d60a593209c6704e492c4e1f8d4650ea0d3c49127dd05c60d381709c2f057c99946678d0a199a0bfc49902fd383e37d90929c0b1a1c8004df38d0240126f3c61b243d1e1630d87849ac3151472d4d4f8ab64a6a6a6c3152809352e2c593729a930b1c9844d478a8e4a926a2c35f1d85350e22687908ea71d4c8e34d4183f607fc0ea9406878f0f1c7c94743a2aa1d0c8dd4d3f80963982423c247108d1cee0ce86db0e7534f638092be852f0a5c1104d3b8a8e0dec2768e329a731a043889301101219548984d379e1a09c269ac58f0a52117c1f687f09a6749a435a474f8a0e1d3a698c183258d1e8e3d182dc86d71be41b54d2d87aa47da686c1bf17f1) (ReplayFast.packedGroup 6 0x1ac4416882f100e0ba25d5c8070fba171c25bc661096d16de5d583990b6e07dc7ec4f2189e220225d2d0f923ba03fc5d2483986ee20e2033ccc51e4101460338050a3d3151c5b451e5954215145524f7f81323dfa8ebc31d1add474648e84ed123d47060f792b2a3631ad49618836a34f48449898650a34b1bd479442d3853e190c169833c9eef08a47bb43b1876218128d0d18d28262efa892c05d224942664bd8e0b03da282232bc61d0a920dd432b501385ca2f927e7c0c11f9d2f7e2768bde9fab0c6484c4fb18e023ec2742c0cb1fa9211e06088468413194c10441158d4604525fac0dd1d091bde1728bf48af31bdc2bc4d5180ea354269ac53f1a69083e1e8820e9eff151480940c384ee030a101c68d04050a9e153861085d31a0c1744f67818a3d9a74bc0531d2d3d7e21f927086db008c1b642b58a7e0ad2312c0c90c491de613d87788fe7065c3f947fb89321fea104c6c304110cde09e83368adb09dc2b64f5984ea3d627a0c0dd1e8129b653693d88e331ab438c4a6d9ebe3dfc27b8a6c986f4c2c61b495186f20ddc4a8519f9ae6186c50e496189e213f44b0505f86f20ddc5b44cf1812a01422ddccf10b753ed661885451885217e27b84fd10bd393e7278b750a7e2dda2c2cfb50b0a2fe25d2c3711749145e28b905ea3372b442a48adca0d71b3c1344fdb82da25ca132c26520d526764ce84ed1331114622784511fb546264b78929063a250a7bbc2772651161e2c38f76a30b2ba42768adaa2f71a4c3488b429a0f4acc5814b9b9a0e2e6a8b9c1bf07e945ae9748bff0a86307a7c5cb790a922dba5f5cbeb1f16303a8b4cc3109ea25ba8aecc3309ea25c2758cc3309da311a575caeb15b9259e7588966a2b74d1456c8549159945665a084ed166d1cee224873aa2ab13b49a9513ba276022a8a8c49126e9453e5c5854716dd195e8a386569c731e4c3cf8e38a28f197425845bb893216ea884c6930582040c27a9108a27f0dd460b513389fa13c44ae4c2b8f2a4c5a17fcc2b05fd352e6a592f50a8229da24ec091086d0cae24e8b0a82530cac31a938081fb04a408580fca1cf040c27a929c8b1306c42c44b0b8d562c2a85ec6ad0115426e2408473017915e6352832d0af21bb24b3c96709da25726aec3891ab93f0634786bf24513efe30c91d68a37152c36b41dd8a3607727c5c549184d294624c8a5083c7078c30949e18a8a15244f04ecba606266a762d2791349132e34684930cf9130e47f8026807f00fc264448588ea121405e410d8ab2132c26284c307160432265c559092a376c086839b09953a0e1348fbf04d9393e2a085451701390e27a84f1123538f6347853f0ac638f2611c549267d2fce0d385030746417a22ed0e708ba485207ec16d01f92fae2a3854517fd2c6624d85ba962f024c1d14b158aba3b1257cc47f1d952a7638c8b6493b7140c6e0471f8a06417a2b7c56f1ec11c6638c910b0e3d2106381878f8ab61a3436b471f8e3e2f3438c871f1082276c3498b5f16b6408c41a8801037644b4825855f0f1e2d724edc2e517ea2fc4563918b03de276a420c71f0e320b9458f81bb27e2408c41a88010d1e2c6458a912d2096157c58b878f8aa2404424c884127ad1c7e0e187188807100c307471985ca1c7c57c8bf317d62d2438c8b5f1cb24e5449647199692156c3498701251e13a42488d6520be2a7407f878f05820b442af87190f252fce57c8beb16b62d245f98c23251d2106291941d10820ec482d4bf396924a3c27a854c97d70b945b34ba58aba42f231dc6390c7602f238fce8316910c8613681d91f7d0b96190855b05ca1c7c85c874e96371a0c86e42e786d2389a172c71f06422c6c34d868d05ce124470f8e6105ca42d47134b1b86421c7c1738491204a0c22562c6f50c523f047304ac185261b1252ec2bb1c9d290e37a8a208e3f1c7c37a832114431a34721471f8e3e2d92483c6f51ca51c7e89f871f0dea0c844a5891b1442241c5218619128a0c647c14a43a82223ea510c91b0ec6252a38fd1330e3e0c845b08b650dea394c51886c71f161bd45609147240a05dc7c1471fa2661bd41908e530e3e2d8430d8a308e3f288419086f51ca6156c09a8a4322a2124438f8ba494870c8437a8e531e3603ec52186c9102e1e744168ddd14ba4ad45624a4381f6426c5f94a2186421bd47298b1b0dea2d8430d8a431442297452d862922a60c6c88c4b1b86421bd4729855b026a2c6c8a88491174a13ec5af4ba581f629749c98ac496370c8478d8b1b0dea394c2ad80fb0d4612445f58ba527263bb45624beb81f6290c9c98aae974b03ec8a78a5a96371bd407d8ba516362fac352914e9f833f04362515197e64a5c5f546f18d4218dc37849958df20d247ae497d92fa26528a7c817183925f60f8897ca2934bb44eb4ac1958214fc55f51479582151c55d513f9cb20c82751c3191d4544ce2ef832095874b145615111849625f2879c2bb07eb387c1fa42d386360b4a38fc0fb0e3d002e34d85750a1a002a85ac5bf26a9407e1bd894486430c842be9291227a416a144c62907fe0a248c781e30ce2403e1498e609a1b0c5c2a886f521ae1b5c33485811a1a3982472c6290dea1bbc37486730ce21a9429b9071246d218e352900e8ae323942b888629d8b02648c6903f1d8a063a32bd0cf0cae4c025efc54906f6)) (q (ReplayFast.packedGroup 6 0xfbc4e9cf05256d26961f7831510820fbc0dd81c31e0a0adc3818ee51056378471389671716247495b8b82931b319c670822b197125d630c92f29137226c1f78e2715e62b540e18aef17be422c570489b87de070c78282b70e063b944158de11ca6226c5648acd09da4adc565891da3224ae471e489b87de226c3818e531cba0adc0e18d4d17b63c1477288330f7e1a3c0dd8edf12ea2f7c5d58999123a2af427d898d036a08324c6c6510bf60f94957497595b24a9448f489b87de422c7138acf1dca20b43ee8adb03862ba48c2897515ca226c95b4975a05e38f420491dc8e0b0dd489243ef9c4e278c1f78705182e1d8ca08898c8e0b389c4f183ef182e269456a8a1b03862bbc2a38209247e3bba1f7d10b1dca20b435f89e31c4e0fbc98a8705130e25d2382d3151da2186451943ef93a60fbc772882d22b61afc71b43ef93a61c14772882d100e186c0f683ef24261afc71b85fb2335274e772882d100e1a3c5068a0f0c32070c4e949e39c4e278c60b8af314022a240f581c318864bf470284fb037625ba4f9cc3112de45a487b49e39c4e1afc3478a152536464c777914f1c4e2994772882d0f2a20bc713868122fe278c6dd8e9b13e5464e94d81c3159e4b34574517f83d643be8ed82d494cb4a6c7c589d0942b442c50a8a6514de15240e1917f21ee06ec488500d8d5a181269dc55b20392eae27b846306ee0f024e9cd3b06f626142e74981a202461a382c9870e0a1afc772882d062e155c8068975262a26644cb89d30a920dec5d581090dad25d64bf897513021524979500d93c627ac2a4929687df201c2f685cf07de4d8c56443efa7320fba781c37b0b9d3b46a0889d1141e1524506499d89ee116a11cc239130a3b44276899d25224c544c042398b9e41945758eb11dca20b498a8239095a29c2768c98503da07bc8064c27862e43bc1ab41df83be18425fecbfd184d261e94e898692133c0c7688908a2ff4a2c53f5147862e45c22a5c4830a96486285ec319232539ee2a484f106ea39ea713c5f31c4d2c2e2a88b0a9c4f180485e868b228e17542da86790cee387c7135147a34a42f2028c0930222014277bc0c51ded405e30f917e9cf71a0473d882d0d5e194c99a4e7b8fba451a585c57d221d0bfe05d8e7a82e305c417f476f8cee1dba4b6c4f712d90e76248838d16160e724b6c4fd12d90e761ce838d202d4b662ad8015022e30f296ac4dd28294b3e19286a506d54b362a389d0a5871ab43e552bf96ea040c49952b794a22f6c2a883190af61fec6e1823b04d1495627884b081af035c1384ea98c5249524eac9d51d514ac60f58f9aa28f451c40b496192c22f9427a894ea55f430c68d4db99a52366c113822b1b5a36e432189d8a55713c48ee52a589ea202294fc6190c36288a94ec6190c3625fa94dcb6f0c3a28ea94bc68f0d7e3b94777882d130e38dc30c897e930f261c30e89e29837306c6ca475383361d4a948cc33186227bc9098a74854f08f4153528b89da29ba76ecedf0c0a0f8c76e52858c521bd432884850c0949e63148402986b09449c7932e95834e3c12746f1a08a4eac3784265808e09924e6c4fb1869272e31486f50d462b0416c49c7939a27144e58bdf138d2b067d98ac10dd149ce27a8934a4e3089416e526d83da3882839c37b20e549a6193832924cf12149204fbd8c523ef43078671201d49863608a36a01f403c7d94df391be37ca7b7c6831edd3ece37a86291f663982929c6770b7e0e8c26452438c22184c2df84048b07160c639501b8c7a183a7d9cfb30dd1169e2d3901a8707120c1c14eb9841a184260bceb9182d0a762f7829d004d100e690807f0bde100c013523f8caa38822edc5a90bb548f61f283df1c7d2b1637a86290d463a54562523b8dea18a4562cac50dd148e62a28b8aa4632d442a28b4ca44f15245bb513f8c321b227abcb911eae2d42531c6190c36298a1e2c55d07fe0f143fd4c17982e187454446f7a27e1bda90ac68328890e3e23d838f25bd3ea62218fa8a253416c914901f804a1e8a70ec947203e252a653c653194d30be57d831d169511e61c383fd08f21fc2612c8271c3a433c4059128982b16fc14ec29d24291e8e2df92268dbf1a5c36f87a310a12ffea19942d286d298635f86c11849221644286190c36298246fd231182a30ba442ca6f0c3a2ffa43dc8df110a21ea60ac37506f23052918c37706f23002768c61b1da138863418e20a4530ed48b0905b0176078a913d3cb0c1d488e3608b86a43f1b045c1521587fa18522bdc4010af535e699586b098df31bc6bc4c27984e0dd46074bfd86ee0de45fe5205a8020ed490284e6a41310a4306826c963316e49368b19004d481e2dc85e8922b4e9c53984f31229481605c8ea4a403156c2ae839ea3fb312c66a92549d233a4486083569b47013c1d14d939b5a04ec6bb4d59a8621cdc0608d589b17133492a86049a43184430980810bdd346e68d8d211a2e08a46c94d1b9b46346c6c54ed3809a0e92156c277055908062e982009d930c9c78842ad818e08a402fc2ad1d92017a6ebc0bb1da50bee6eb82faa3e71dc411851ef8d0a209c40583790b8e1984867456f8d56143c097856e90c715d443151938aa2464a80bd01727b538ee51b854114692ee65d6837b17712fbe27b8bef1c76377a312c4410c493f669668b3085d3) (q (ReplayFast.packedGroup 6 0x257e164895e95ef02f410692a903c50e5e28283970bc12bbe2ad8117208e477a1cbc117072e477a1c9c393012a449a575c4f323012b8e341854920e52b660988ed88b8f186c56c449d8632024424e445788ae171a56cc1f11c4116fe2df8e148cbb0ffc14a45cd984a196c32e91170b99115e32e845710190e6e1cd8cf091ef07c447b48058d06201254cc6ad245a0ebc57543f987f2078a523c61b25c928b6577854515c1278e2e190988c7718ec308451d8c9e10da22bc7e31d25044e2ad811306321474630916d072e19dc24b8ddb08ae0a9a4bdc09325b125e69dd90c10ca125b61069266923f0de41bb8ba8921f19bc9d9401f8026007c1d28b2e90531bd431490cd1cc21ba40d8909a8bc3357496b41ab83561ab42e185e108f6026418c855d0c82193432486051f5632544eb8e53093a48340ff8c3d022234e22f0c1ab0b860a3e14780990632275c23eceb71e190a3e034864b1bf5099e18c8f0d13ad06ae0d5848108f611f403886ad059a0c4423f85c3051e099c41686410c9a362c62581fb1bd225e42f6899088fb39640d58641059a170c356847b0c0a16e48c7847d051f18a4147900f1b1511f67e281ab08f6170c38c847f04ce20b43ee88291c6e278a11cc6730cee17820d5c6ad0472357c38081ab12da16e49f284b907f2402a0d5c2cd047242c45168d5f0e0215742fd81ab09d23f2435881c1105a20dc10687b30ca20a7c1a08a9912f628220d5c239059a170c35681bd0bf607ec1858d5f0aba3b7457b85fb076e162c20381ab0a16373c6cd8dad1ba63ea469442398d5a0b3411c8311123e099c416855d0b8611f45238a8d116e16e4266890f0d1a491c24892070d4e07849df829d016e12e408780f90d9e4732487c5c30e32243c16683310d5a148c56c919f1b812a36356896d8b86181223ec5c303f61ab416682390622247c2fd8a8d12da11f2546c7a5163d11f6166833104ce20b45718d951b821e941ef8ad90b8a36f211cc5c304721c64166891f06621ab418581fb148e11f427b89851eae3652523c3ff217511f6166891f0b8607ec356830b04721c641988267105a1f7472c882915b22c548cf8e5112f207bc6ca423988fa0b3448f86ad0b8617ec6dc82390c36467c54693fd148d36e635682cd0616247c198896d15c6144c6e0496d9c7e170c0fd8331247a0f8c6e08d9b1b724fa4762491f8dea4334755907d05b1243e27e84f712da247c98a890e87170e2c1fe87f095c73f1416685c3233e2874776876315c53ade2ae8095249d3ab62ae80952499378e11d88c090470ffc4114d5b87fa009a69cc3191ab51bc626886f095c72a9429f8aa295b3378c414cd4b0ec60dae571936f15b10b361668829062e423a166c2cd0df220a42ae83170d5a06d40dd81bf222a0c3c92e89951d920daa133cee50d6a1ac434982669867108469f4c278e0637d211cc5c32656427c11c4b1f8d5a2a0c3b18339a3a213d427d8ad8859b20a43818df5285e06fc1668ae9036a0ce2166c8290e0637d4a1781bf0d5a309c0da820d059a39124f1ca351c3a28da22bcc3d04c21854308845727e91086012925e82a71ab42108152939b27349398b76800b25ac9a7800490531ab42e1870310520fbc3be90d9056e309c19383291a1a42cc94248298e06170c4148e530ef920a62e18b1f056e1c0c35683ef184e0c6c0e18d39037e1814619861f1052278c52e4c33862e0adc9208fab08ea44ac7414b419866306258fc5c30ef9287e3b18a348efb07ec1f745e1a01e48da133cb4122b213dc3d28b1e84c7186c93641df86e2172a0d5c21f2186077a048c3ff0a9e02c424c91450efa40a40d58263086e0244789820d1d6d098e3228eb72135096e23f87010c4e1334328806904b6088a0b7cd5f08fe1c042aa83ff093a38fc21b80490122099c13186510bc211a40b7820c92f7287c4bd8f9a9ca3283c70e8a109533201c2f6899324262ae2516c68f0d2628b454c4b158c361d8c58a449d8a9e0ffc728866d0cd614d47fb918f035618b4106909b093928b63b18a2c9d3718a44fd83f49bc71a0c40b8de31e6a39a60f892609193464480b88c89c87124c624d18f2052187c6244c33988e2f7c6194e1d86f24aaa69cc703099a4f9431381fb04b24aa492085fb1e01329e37a90cc980b1afc5cb45a78e3e169c89c4bab8b724fb25c0c61906f60ba24e5ce9513950ba634082e90caa194c86e4a6589ee299258ad3531ee2432a574c0b705263ae253fcc0f0c3a29fa566cb81207a2dda532c61914c9162622c858894cb34e41bb8ca694bb2bbc5708bdf15a9288672193a89297255c4ae8375129525464a88e1c94373c94329865f1cd10cae011832a942b0c6458a454b8e02152a4fdc70314b927ce33b86108f4f12543d349d3862a40d24d3d32525011cee0cb8eac850f0a1c39d42038a12080a4d2c35b1ebd226e146909c8e2b13b438a43ef87de0d4c71383ef0df21ab444d82b71e0a2f6c6138329064e18cc78892690d42181244dc3ef10ce45ca420c2c1134d0fbe4d2889b07de0c544e981c31082278e5b989e313de2f7c4fd49e38c3250424e9c9a51136389c0e192fd0e0628840dd89f2934b0fbc3818e53134925d62a48974934b0fbc0e189a5056e1c0c772882b1bc2278c4e98c0526222da4276891d16d5278e0e189a513c630149888b6c93c7) (ReplayFast.packedGroup 6 0x2b48558da101aa3464058841b03fa104220dc0d101aa3464173841989c2364a11bc0a9015e034405690ab1b42035468c807300a6157c05880dd1b5602fc6608407081a106420d84171b52369c1b093b91452360c11b8db1088609ec2678e5f0e361f0c40186230c42065437044cf81aa34641738dad0152330c09a8d93027a359c02684cf01d617ba11bc40701a203746d5840d1b52105c6d38361277214c405480af015a42ac6d080d51a320b9c0588cc30c16181c6cf8275048e08dc3bd87771dae3d9c72f8de9026a364c7f784cf815602a402680eb14990fde2e98de885cf1344068c0dd1b5602bc6618daf01a216346d683d509ae133c173436b87be368a0fec2430496091c6c48d9f009e07f2068cdaf06d603446d4861304f609d46d8860b1b3d034606e8dab088203443e987c50c2609ec6d880dd1b5603dc73b8da681a302c406e8dab017e119c2068d5301a246b46d0436b814e160a079c4d91b59029e06e8dab1b5e110405880bf00e603cc6bb80550336029a079c0dd1b5636bc22080b1017e02bc05680a901aa3d3c68c8da100a600ac1b58da906ce16047a98d8301e63c6403140f39a3200ac6d080b101ba36ac05f80a91bd203cc72f871d0e4a1ca43ec83f7010d03ce0798cc3026a507435584d909ba36b469f813d1acd160605880dd1b5602fc3e8846707ef3a1420b8db101ee369a1b5cd190056368406e8dab088202c4056840d1dee459412182471bd2428c6cf40a79006029c3e8852508ce101c20683f6816303746d580b11b5a0efc1b543f79c0e36a2058c0dd015e0fdc2f280d501610fde05784d107ee369c78e85d709b235dc2c0861381b636822c0c5810b07033c6a9458181ba36ac6d8827b1b5e110c05f8073276e45321fbc0dd1b560eec1b5c0d51a310c962688dae816334646d583bb1e3a369a047cf251c9e1b9c72783250f9614f40588f2506d6090c60a83ff02da4f94302847b072646fc234849f011e08fc0bf43258bf217fc309836b064a48c44f48a4b07ed14ee96e9212864b0c942c1836b0a7a500c5f5876322b50c963098a991c9e160c18b853d0e0649746fb853b165e309c1928fb515fa28b2192c3250b01309e2c182cd07ed2cbe3818df71c9e309c6248582953314f4a0145838a7a0c5c8318f5e8b031c0c2c086eb0b064df24f4cb7b0a8a2e32309c9bb0a8a26da1b1c099224e05b41ff918f1f56184c33b86790cd619c411d932d1de20d8c13843f7a4722de21b5cf251a963d7c7c78f1f1e7e026493f83190a7a441c1b58a9903ca275c03483f70d8e27a254cc6c722fa32549b7436b8d8e2a641b59411165d2a6618c927f220e026429e8a9903ca275c03483f78a3a0fdc5288f3295331b1c8be92c51531325635a8deb19293e3e6a58f8f1ebd27a61b5941113d13e3e78f8f3f0d8e47947b8d411137532563638c950b9d3cfe79f927f17153cfe2a28f3e9ebf2df42a28b8e893f127c9d68026894317dc045416d82da12849964f3fa4fe2de2792cf25244e2db2792c54523d1352e344853d0df63c9463691711a953c9618c8f1f946a151451c43298652503277dc13713a937969e98de49de315745df8f3f0a693bae18c8f1e88e311c475691a098ef11c45df44b78fc612da56cc49115b231da76ec1032056415a768ccd1035635ca40cc0d510310bbe37e900305dd3b2e2ff82e4950f17fc1cf42efa3ee434434e80230936139c0a681a105de04ca514c53325fd27fe03b8fb88fe7039429387f29317262c4ff8a29260e28624ffc9ff14522a1a6cec6fd1b393b2636492d31ddd1d3e2ad874e9d6f0b0418e9368871b1244283869d263647ec1c692049c17081c98b82a31dd530962a2810309de3074259c7950fba0b4433284b2966b17fc3e54adb8e06451a526d4230265278e2f9860120b525f613b82252365030e0e580c3044a512a47fc9e31c162adc0f58a4c88c3118403743e387c62cd2200ca6f25922b6a1fecc2512f901ee03d8081086d0ae675b93e50b860d9c2fd83fd0d5216e4a1793e5099a156c34686ad0922352433e8bab0592045c47f84c9000a4ab41f78ec904760c644bd827115de100415c90049d931aa434684cd1bde4eac72c84d927450ff62dc942f27ca0ff4248868d20322eaa75bc4cd0d1a124475b922b022e043c2dc942f27ca3b161b380269d6f17ec2e181ab0d1a16e4248855b09924d3c4b586a7059619f253fc1fb0c0207560ea8e411f1e07ec16c808a94c7298c53f43918722022a728cea31c9b3adc0ff4e3f905a20ac3f58de11191109621286d684df08ec1374e15a7d2270a61ac2a31869374e9e08f0081af3b7c06b80709b7302b47db4297852e4c4c726439b822e0e6a035d0c9098900fe03591e7007d257e8108efb04d902ce098895f01660872294c7eb0a51366e8a1843492bf1aac4af4d5d8d121bcc6fd4d398a060e7438f465d89321a2c2d9865c9a6b0dc469a438b87163b62694c687133d25e684d843a83a7074c4bc4cf18d063efa64ac371224d11d692084750c0929f68c68bbf06e20fb453e459b83e2166a625c6bf148130960f781ed141527a659789e90a8227c2597c53f272d2c7e18c9348962b433c3308b1a92070c5496748f789223524778469f9d964c0c0f68a108bc323fc2f045cd8d060de42e641dd8d3e1a240ee82f491eb23dc47a81ef1205)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4840d0c0891425051e04483b9077e369c68c804d00d900fe09080f51b5a01fc6d5808903420ee41df8da71a3212ec2608147007d068607a8dad00fe36ac090800f09c236bc2c6814512910646714818d9ee604f60b98d8282430f2c67d40f58a0a01fc6d581210a0e142407a41218a1201fc6d584bf1b4e04cc251800f011225246d98d190062510438d871d0e921ee41bf8385001a170c17284d1129e13646d78567024235da099c0890776001c68c40f5897e369c27480ff001e104c20b84151aa6458c68c83bb123630ec4a640d5a88210241ad91790e3901fe044807f1f26035407a8da9076e369c1ad84a3001e48840c68d53006e103c1bf87bd0e4a397c1e98d1881eb01fc044844b091203d42828dac81eb01fc22580d509d23e7c20280250032353a06ac07f01120f1a067cd89001e34643268da11bd2021612589d480ff01fc04240a79cbe06046a9408583063e0a03fc5590d9e029a007c089026a003c6d580d51a3201fc6d68d93027a06846b38ee9010a033c0e38d811cc64fec226908f1e01033e0078dab00fe035468c8dad027a359c0c18cc30b4502166618089026a003c6d580d51a3201fc6c981a11b5a04f46b38483038e36040c2901c80ff01fc0678d5301aa346401580c100a601cc0078dab026a19043268db11b4209ec07a80850e4e1cbc38782ab06763b545fa81910eca36ba07ac243048e092c6cf81d51b11034612182470496367c53f8d88819f061c0c4800f1b56029e6618f8080ff003c1f28daa801f003c09a8edf001e01fc0c08d6680ff033c68c400f826a330c0688da7001e35dc03f80b9014e34646c981371ace12fc1af83c91da638b41da85b127864182053c0d11b4e04d404491e680ff003c0688da7026a022403f8d9323ce346203fc0d11b4e029c0078d77026a330c1f08d19026e359c03f85a10f1501fe0538355001e35dc661813501a2369c1f08d19026e3c2c6b3400f834203446d381350112003c0998ea5002a359c26c8dad027a3d1468c400f81a2369c0078d67026a02248f38d19027a03ca007c0a701a2369c6a981350112330c8f3835f01ea01fc0408d9f1b523464015800f05e503d6026889b1bc9029e0688da706be022409a80d11b4e479c68c80a71b5a04f46b38d931dd21aac0c180eb077e354c06283cb009a354c68c802b198603d476983a30976101c043872b1dae396c6f481d7a1b230ca053c0a7011204d40688da723ce346409b8d6702e6360c0c984bf1aa634640298da100e603dc7598db11b1237a49a640f59b42354c2e98d891bd209c488840ed818a431404340d1826a022406883b7077601c468c40d19aa6105c1b8845f01da03d40688417018a43146bf40f5810210d445740ed81aa34646a98da101ea1eec06a8d191b42354c07a8417006e0dc422f80ed00fe02046cf8da9086a091c1ad88cf1dee0dfc27783d51b5903d620b872b0f8e1f544108e81048e36c46cf860b284236a2076cda11a32105c01b837100e604d476b8e5b1bd2033c6b3804b01da03d426e84d922cd03d60298cc31aee364c07a87791b6234b41ac849b09ae0e042e18c3281eb066c19240ed9ace014c01180eb01da35dc6c98d8303261de46968db081ab04d40448aec81a3110c2208db1185236ba058c4170be102a676f8d52814701c4044c0d1015e02ac0568f2d01b6354c6d080890486091c6cf81e104810226054872b015602b40578f2d1aa6035468c802b014603746d580bf1fd6401c0448da71b52101c8ab40a98152359c05580ad015e3cb46a980d51a3202c476b8e5f019f04dc09e80f31aed02a605580ad015e3cb46a980d51a3200ac07a8daf01a219d433d80b101ba36ac0548cc301de05cc6c18197019e07f40eb8d3f06b207fc0fc85c30ba6090c6d384171fd64d0c1c041fd815602b40578f2d1aa601cc06a8d190056036c6d080dd1b5603d46d78441016237a46c48e5b1ab2092c38e827b04ea1ca46d88d9f200e182c6d440cf81b6368405580ad015e3cb46a980d51a3202c406e8dab009601346f48d891b4e396c1258eff1fd5028e29280dd1b5603d46d78441016202fc0678d5301aa036c68c8da1014616346d682e709b235dc15093c703fa360a150c02b00a601cc3ae8ea11dae1cb47a38e5b054202120fec0db1b42035468c80b103fa05cc41881371acd0b9e07a8daf01ba36ac2c68dad0336029e26c8d768147033c6a980f505ce028c05342e7817e03746d580b101ea36bc22085690fea1f5c2364237882e4e346bf41fd81a219d433d80ad1986090c12382e681eb03746d581fd1b4e104406a8d1928821c6c3a484e11aee03d47b98da51b06511c11b441181aa3464268841883fb03746d581fd08860bce07b8db085cf4efc6cf41fd83fa13446d641fd83fa034427480d51a320b9c6c9813d05e63ba46b342e783fa346407ac0d1016202bc05580ad1e5a354c72f871b0e9203d46bb8f731b0641ec0df857d251903d606882f301ea06e47e341fd815e02b40548da5019e354c06a90ab1b4209e40fe819909c235da11bc1731acd07f668c802b00e6034405880bf0e6e37a40eb8f6881a3160c06a8d1905ce034420c81fd1b4e08dc05480af01a202b48558da101aa34641738dad016203746d58e5f08221c6c39282470f6a1f646cf8f2f1b62182c73b8da883fb08dc05480af01a2) (ReplayFast.packedGroup 6 0x4cc004c3ed010603cc6d780891a3236b400380091b0600340d280810b2e47d4270863302c216145fa400986ce03040038d67066e00fc0048da6810736b40038d67001e330c0768da7095a00341e98083018a35dc0788d8301de46ea078cbd920b60204010801501f22c62076c0891c1103160a580a28107001c6b38dad1986022406284231b4e12b41b384531c5a416c041849901da03c47b040f39a32030401a40f1800e359c6d68da7095a465c43485f90be64fec5ff92c103562f8c1de814b1a3103b629280071ace003c27085331aee360c0c98742818b114c7038489140641e2058c08919860f442138453248a122201acdad1b52001c6b38d19005a003c01a883f1b5500d66d68d19016200d40448344806b001c6b3802d001e101c21384231aa6369c1de80348163346403f858b1b5a001c6b3802d001e369c1de84ad09fd01fe68c807f1b12003c044864d08fe19046d08de91b62031c13d8e8f0e461c3c76782a91aa6090c85f407f87b6001c044804f0ba611dc23f807f073e3b344b58ddb0f22131203fc42d0912154c1cf404386c24714703403389a201b46d7400d9b5603140038d670066003c0788dad0086369c1dc84ad1afe02c4395800d2105010e0788dad1b5603140038d67006602241af807f1b52103421f808701da1cc41db83bf0fb2346423580431d7a1634a008dae80ff0d7c0788dad1b56001c6b38033001e002403f8daf0b1a11040768fcb080e34647038043079a471203fc00906be022403f803f8102001c6b38033001e397c01a84071c0e28a4292803f1b0503c66d580f1018a001c6b38033001e0f5c26884d91b5e35dc03680e30e961ca474f8d7f010e041c6d384070946010c7c640f19b56001c6b38033001e34647e88da701e200d420680a71b5103c66d5800f1a323f446d380c5001213446d48daf212203a6395874d00db001c6b3800f09b203a2002c005000e46f4003806d009210a41b08601074d00160448429217e0c641ef9051000a141c25e913a814f001c6b3800f0012134426c8daf1aee066c8e38e290e42397c7098d1880db46f48284009876e022403680f1001101b61db80891b5e029c744806c814f0edc1b0845320b6001c04480f51c0e149429780a71b5612242f98d65073d029e0038d67001e117c22080a71aee1d4c23280f3026705d46a940a7876e001c26c80a7206e010c1d040f5876e114c0448423085236ac6a980c5088203cc6bb8e89014d03ce03980071ace003c04480e303363a9c139900480db346407883b7000e359c016800f1b0603cc2038423085236ac0538d53018a35dc036808681e7416c70391ff0be60e7a078c3b7011213446d683bf1b5637fc211853312e64f4201fc0071ace039438d871d0eb21ca40b38089032e06546d78da508aa44ac857803e81df3e7439f40e9a4b235da070c407081a0e840248d5281a30f5c0ae807080133a2468c4007998600240038d530112011406880071aa600240c58cc3044503468f6809a80ff382468c403f9b3e211c6d040079e2e346401580071b4e0134004800f037a05cc6c1803f1aee03ac774897300fe36ac1af80a7006a101c206906d1b5202049dc8ad90231029e6d58d19077e03ca03fc1bd0182014c2c5800f0b2e37fc6d78da90e76149c139885d089a402a01fc00f032600fc2cb8daf1ee61d2c3ad93c70a4a149c6ff8da8807f03a40c9800f1e4636ac68c802b0182003c393871b2122021c72f8da9080e0efc1b0906d1b5900de6d8827b1b41001e00380c1007d001e0048089006e36b4003800f1a323f442cf8daa806f022403f8d7702e6029c01b8009001e0ef401a8fcf080e36a44b98e06814f3ce468c407f806e003c03f872d010e101c2078da91c0e14940538d8303260382053ce070012330c0be907880ff003c0c840359cbe03047e64009806a00241db800f00fe354c1f4864d1a323684068883080ff00d46618f90806b00d46d383cb001100d609e8dab006a35dc004800f1ee638a4390944107b2346201ac0891e7200d468c406d9fea3dca01fcf171a3100d60078181014d002600780890012369c01a807f1a3200fc6d594410e361d2426c818d1aed00fe01f803502ae0224036800f00fe23ec2fc85ff0c9a37a42108fe0807f00fc01a815700da00246d381331b5617e49448fe0814f3f446a9407f82b236ca036c035007e384201ac03f1b5a438c0048da7034234641de803511a6236427688d6806b36b401f90e30012369c0d08d19077a00d41728bf101fe01b45d1807f02d648b41608e3921fd01fe01f90e31b5a01b40048da7034234641de803505ca4fec044812f174e068c8788ae9066901b66d6803f21c606ec9fd40358012438c01a808b17a618a453f8d8a806b00246d38dad034234641de90e304860c6468c800f227620c40c48d528037181432683f6801300fc026835f1ed6002400e801b0be63892004c009007e01347b585d101e203bc0268f6b06be0e8466193c3252a1a741c84009807e01347b5835f07420224013811902ae01b42ae927f1d6603dc6d88dad0392170c01a8d891b5a0224661800901763c742fa8a6d245a2f3426940359a323624203800f1b4237a474780350e4a354c3ec842f1e5e36aa01fc07f1b56071c68c80f51b5a048401f8d77028e003c0b98d831ee638a439080a6838f)) (q (ReplayFast.packedGroup 6 0x2e34072855926ca03ba078c1ef054617b48f940ef8b524de414c40e58d7e1a245bb808f06f2291c51c86fb1bf5033e4dd8aa5019e2c045af8b8b01da2db2067c0cf171e2d7c5c58b6d06ee2a944dd81ef01ca398c18190c709d224d476e912116ed03965b6861906ee1bec5a881ef0b9e203c3ba879d05aa0394271893481cb0174081823116ee0a8c2ad80e481db0ddc30c81ef23524702067cb6d154a2e2c30c8f70806700cc5c78b01040e0c2c7cd800503de47f45c54033971e2c0401992b1147100ce5c78b01040e1a4c1668b8b21a64cc418d88b90066180406740e9954a2d7c34185c316021a4c0d58b6d20d21ac430c8e7b06ee03fc4178b7723c60ba46dd8b8d1cce2b3435385b909964d3c4b582ca81a326ec55281ab171e17e45c6860301a103966368a3881c307bc4dd40d783ca4acc55240d196021a6410393bd03de0fcc5c780d50f42204416e85db06364dac06840d58f2a4702068cb5f1602081c18d8f57154a4ef40f780d1024a0c1c49a805d276208ba068caa51472436c8e040cf971e0b340458b8a819b0c4c17d40c9a4f62122062d127092640f40bd932c81834bac2f2920a8163187438840a98bfe42c43e540a78d565092052c1f3131e25dc0f889ac81473de45008a8903d62bca003c8f5000d02763d384c281370bc47864089a36a473a043c48d1c7d020e249816d1c8640642f7407f825230fc84d406d840e0012021ce1f1e6500fe0b683ff237e2efc1e280950bde0a7411f80a4807b12345d2403984d6035a01bce2703ca3e6a019c125061e07141fa400f85460c748ba400d8bf20a5a004c3bd077e363c7018d90800f244449081eb120100160028da707960022002c00d1b5a00241db80071ace00e468c802d000a36a400784ad01aa0f446d5400d80120edc01c8d19000a36a400783cf079236ac6d380c928821c943ec922e801300e468c80051b5201e40038d67001e00346d380331b5e111401b83bd077636b46d584d91aee038c0cd80090c9a3a9c0638da0806f00cc6d7800d1b4e001c6b380391a32003c661803700da38a4390944127d6397c6d580c7013a354a01bc00d1b4e00146d480071ace003c0448dad207212b44a38037080e06f42048f931b5500de0078007001a359c6d38dad095a00e40028da9006636bc1ad8d19005a0dfc3db87bd0f6a1c941868e5f0266360a019c00d1b4e00e468c80071ace003c27084d109b605846d684c7095a0ef44a3400d800e359c01c8d1900a600146d48079001e022407b8db1088e00cc6d580c9001a134426c8daf1aee01b4071819b0e961d3483b944f13fe1ca4139827b1b4a367c6d08349057a090c12e90071aa5003601b800d006636ac0028da906be00e468c800f1b5a0efc01e8daf0b1a2f5c4a48e5901c100f60198dab007234646d683bf006e0d7c0028da9000e003c27084db02c225148fd80e0806f00e468c80331b5603240028da901ee36c4223835f000e359c016800f080e00dc6d683bf00c21c943ec84670b1a36bc7f89400806f00e468c8dab019200146d480071ace014c03c800f0112134426c8daf1aee01b4071819b0e9a41dca27827304f636946d08349177e0af2006c033006e00346a94037800e162c0028da901ee36c42238d67198642040ba85991b061fcc6d7403380720224019807f1f2500ce66180890066354c2268007080e00dc6bb84d9007a3acc01c80ce806f330c04480331aa600146d480f71b62111c01c8d19007e00dc6d7403f8072346406080071ace00b4007819b210d00ce2178049006500e607683d9000e359c6d380051b5200e46d58409007e36b425683b90086366c5ea4043807e001c81c403f8112034201cc3dd007100f68cb8d651e0100e600283d30112330c01c81bd1f2615748e4843880730f4c0514037801e02246618035085e10b47c080091aa6030473f81771b0500d62cb93d080673e4c82993b2801319343208036800b002401a8d53000a112c21383e50f2100166d580051b4e002400780330e36510468c815d007100ce0048749006500e60548035801200e401a800c80733464060800d000e359c0028da7007200246a184d1080e36bc0748086806b05741f34005801200140538d528013001c0048d53006a00f401f8da708520f34021403f806a00fc6c1809b1b5e001c6b380e50012354c6d6800f1f0e1cfc3a48e331dc635da01ac09b1b5e00246a983ed1986346401a8083018e36ac04ecfe31b41026e0048d53013602640038d671b5a00246a9809b0852369c2568039084e36ac1dc8407007e360c072800f1f0e1d1c3de83850b8607ec00380091aa6026c21489a31b4e359c01f8d8301ca101c2138dab198642042cc808f001e36b47c387450e42510468c8039077212b43a387bd06fe0d741c2873f0eb2157c1f68cc11b1217146f883d902ce03140c98d76813711540038d67007e360c07280091aa636b4007808901de369c058809b019a006468c8f87066e101439f809d0a4a3e82058c0ef1b4e00246a9800f0112090c078803d008e34646c481cf04e608ec6cf81cd046a1dec76b9441016236aa078c0ef1b4e001c6b3803f1b0603940048d531b5a003c7c3873f03120c646c18081000e022466186d7039e08ec6cf8faf1b4a3864371834b0c223484640833081df00240028d52810734640648034807f) (ReplayFast.packedGroup 6 0xcd68fb8fe124810cce34e8e630d121e02020c27100823502192c3cb26350c36906908c85f71a2471742f3a15e3d72178c6831a510b9e056857720150b2e8d18d26822b0454a0f42ab8d7615d4793864110890aa637980ad1b6e0ac431a86510b2a180c9e842a187c644d481c42758d7637a2123c3791db908d63648f6f04171e74978420385d6425a04fc1c70d3a091c49c820b125e027c13a81c70df608d449e8695040600cc35f86890aba0a8449985630dba213c15489371bf238dc48242a98bfe071a150c20b125e157449c8275046a24f435f81c718da2464482829d0cba24da14ec5a90b8d09d612e8203038e141c047409f841624bc101803310b6187c13a808f0a7e24cc0b6918f07fe027c2f74275841609d43fe8807038e24e42ff8937041624bc37d868911f2484c6fd890484eb24bc30f827504ba13a41018591006509d61018033046a24f42af8563209a24ca105c93904ba13a41018033038e151c14e892d08c617fc49b87cf10920fb4406820b04e90a7630181c684eb09740e385071262080c0198235127a14444968f4327ae24ca12ec1c70bf224e42ff89370b52246447c81ef0df6080c0198235127a1afc100892f0aba0974363808f0a7e4194499880f20921e7490e425d846a24f435f81c70d12098c6fc89048407071c3018203001624b412e837106f21c7c498400b8016071a12ec919230e203c3d9825d038e42e44958ef911f1097648c892d038e1bf4344892f015224dc1bb825d0a7a15242a18931126637e428c890501fe46aa12ec92f125a02a449b8377123208d449e86bf038e291c0054235846a42c40194235838e1a6c12389391cc217fc18d893711f2097485c8d5d125608d4482425d838e18a495e855f0bfe180c496892f1d2a1d3c4998d611261091e2fc81c6841720042af845a838f082c0e38937006e022a105c1c70c0224da101c0a9126d071e49d8037127a246498a89051dca20b43ee8795100e071c10186c7041624c4108837106f2463423d892c842348cc07f8fd503ca5132105c93b038e00dc49e8919262a241418c8ee5106a200442d87a50436020c4968033126613dc82542039276082c48c41c7927624644978619041500de49d8919006e24dc10187630422241476d892e806f24ec48c80371c4e07944178e47225d00de0e38925123200dc49d41c7927624640e389330ae200cc123892f1c4e151c0f2825d120a187450d8e0501fe13a482489cc84bb1a2c18c86f522e1091e0e386e71265071e3d886a310b604a412381c701c224aa123c93b0be624e434886b1105a1f7405480330a7e1bd43608681125e02c448280a91ca624c44e6860123ba0dd4496423f8c06387c34d86f30c520b6437485871e661944218940705263eca11ac53b265d002e99d855710ae1a242fc891311ea1a74005850d122e1afc34a90551226170c82d83331fda3c741da890d1fce1c7c1b4890912160afc2468804845f07bc16a8299096e1e6a116c31720a9085e10189188417504447c420383de23e2100c6190a8e1c220fec80703de11ba0f9c4f909e62dda0eac4f11a65073e30d930d2569072679b90fe801f1a5c00741c7a1ae3a6a0d2c31912f506862dc85be82d719c40b54167a85e3ae205cc0b902cd00d606e8034832f15047ee40ef99b203ba001c639000506561ca839c83271a047b2419189e2195a0c6c4f90e0905f62d9925282e713ec7e0416b8cd61dba033c31900cd059e05d845082c30edc48a4159809e08020a5c4ef04160dec9c34147837e01c209ec6811d9104ce12d8604821b00bc83a897c820f2cf4623831d179503e66228b3e81eb04942ae834281e70c0c48140e98fba1fac01e40e5865a3cca070ce611cca20a2068c08f13a1033e2488396806700cc0678603171d033e06785fb0065033e5528033019e28e43b180d0819f2e343488aa50066033c30080e11715033e358882d0f2a201c5528033059e198c06780d18c022e2a067c0330b9647841b892d116d900ce4dd80e501d22e3401980e5171e03445e680e9171a1a44357882d0fba03cc5bb80cf11722a940458c3f1c3e04a405e80f527be439c585893481eb03445bb8b5f11720dc41ba8b6d213639ba079c1e5019e389c2ff8b8e81a3033c0728b8f01a2035e0f28e2681a3034448380e50116033a068caa501ca2e3c5af89bb01a2035c0748b8d019e28e407982a318822d42079c6910d5e20b43ca8a39263a0afc4198773045a08c4102805d126a03cc21e8b5081e724d434886af105a1e5498e82bf0e2503be2ac85b681d317cc06740d781ca2e3c06880cf16021a4c357882d0f2a035c713403380662a92068c0d1171e03962ff80ce81a32d7c27e8e591269033e45c8b8b019e03445c780e901ca24d407784e9179a04343468559002e00841638f0f025e409c10185bb042e1624a0a40ef97162a9406780d1171e039449a80ef01fe06ec5a887630d6a28e44168837100e1ecc8a4834103ca0a7c93b88c10cc608ec2e58371142903be070930e81cb033c5c58aa501a22e3c3b18a3901ca3b6c5c840e59376033c5af8b8b154a03445c784fd0d6a20b43ee80e50ab2201c0f78c6b24ee03fc33185cb06e246da068c0cf21720342072cb77011e0de457540d18bf22d7c5c58aa5019e03445a889bb01ca2e443bf893500ba03c46ae8a3881cb))) (q (q (ReplayFast.packedGroup 6 0x1cc03b81030f0a22ea153c50d028d07fe0e181ff0066230c86388b5054e051c28388b0854f0a9c1b090b911290d860a384e900f201d472583750a22224a153c07900ea3ff43f687df21f621620ffc1ff11850986863891883ff0c5c37f868922e107562838146834b041c03e81a50c3205fc08380d103aa296c1bb91e305722a020eac1a501a2170c38c854714c906960bf81ab146601f40834193892e124c24a80cd034a009a083c1ab059a041c0c981d5139609820eac1ab03262ddc068937b011e170c30c81d50e31064e0c98bdf032613b408381ab15f64a3c0ff8b72832703440d5819317aa2c8427b8ddd105a2c8456480d513b9064e0c980d10b861c620c9c08f14c9041e04780d103560b343568ba3020e064c5d48b0d1742186441c869308c6478c3578bbd105a1f34795841c832706ac1668bdf1695041e06882cd0d5a2e8c04781ab175a2ee45bb86191a6503460ff82a706d203442fd810681a31864951837b01a22dfa083c36906c20a9c0ff81ab1682023c30c82cd0702041c35f819287030e045ef8b328703186418e860917be2b721b4c361054e18640ff817f00fa156c67d83af27220dc407f91e3151628ac75b8a1686c30a9c30c82cd02fe0d8403e8cfb075e0dc48f18a4e86c30a9c0ff82cd06c22f3c5ef8bc086c30b341b0868f054e18642fd8bbd0b520b340d585c315663d544e34361811e0a9c30c82cd06f6478c8aa85fb17950a9e16681ab169607fc0d5817f054e01f42ad8a6914464e4450680ff1d6d0a9e15381ff035617ec1b08b2b18324aec416879515aa47044f2436183562da40d58afb09da4a3a153c1ff0356098660981ab23ae2c8a0ffc2cd0356272a0ecd0430b9505fe0bf8763155a1a3c30d86bf1dde4c540ec80330a8e14fc4478a9f01062a8a0ecc08f02fe186c3b189d1155905fe3b1803303b21ad441b87b303fe151c0bf8a9f03561a9409490d701c105fe0bf8a9a812b15743f8843b012a05a20ffc1d90c363bb43608aa302fe2a6c0bf803303b21ad42a888370f6620d440088e50abe163c22f82d3194d076601984fb123213b472c8aa082ff0d4c16640cf836a39d2050c68d0a464fec6774091819a07fa03ec55b0632033c0bf913b00fa156c18c8091019e063c04c84911a8a0982048c49101423ffc18c80cf0ab6396403e8aef021e05fc346913b2116394c10d831906be4a841b48091278238b40ec40a1920e0124050908b0661099e3c083b48143422c25f84e90632033c2ad8e591c5605fc48380490d1a0c4436b913b153a02846688d731da20ae45cd93a10b5220b44039131023b30bc5b940a19b7a348c1dd86491b7d01f603e864b1ca501f6050817b063209c408b810f00fa09bc013878f0df6033c2ad913b0841028608e80a100460b8c5ec40a1819e12448ef855b258e0c6413380a122760e8a133c11d056e124480c809924fe099a08ec55b258e12448ef8907019e0c6434686d70f960a9c1c0801906c218fc08e43818922477c06780a107450a9e2ad8d650d1a0c6436b8e59092247ec06780910132067c76a907b2226481c82d41d983b21704153401d80260072190c32104d10dfe18c8e1f24a10d7618789d284df1d8413840cf99f60e5418c91070f4a1a342ad80cf047a3eac31680cd1f864bdc3fd40cd804a033200ec01d15e2013a066c5c1047a0332130cb1723bd05fe18c855b20a905f60fc8b34809f07fc876404980920b1c164804f02fa0204762417d809219e4307855b06321a347ad41698102356a027c1170142013a066c6111d861852050c0130632024c96c92fb1dd609bc3fd404f80920b241638319009e43b4013835f2385013e02482c9058e19e402783190922156c8ef818f2826098430a404f80920b1c164807d004e156c77381fe8093156c02483810a0a39641bf835d2272170424884c9009e05f424884c91aca0c6404c9327014205a476a878b241210da024c3810a0e39641bf92070d560c64248868d21da01240668cea81231b9c048404986ba44e424891df063243b4024826f1f4e183418c8eeb02fe4b621c0c35d23790dfe1ae91bd0a0a1db489c92070b6618121b4d327004d0d763559139021e16cc18c84910d1a075c876811719d5033609882c900421aac0668fa483f317cc70f8601076a278c2da81f90c82183a0fcc6f515e217cc3008e1f076a009400c8f290b6a17540fc8355987e0d2e7998ca686871b243ce82d5138207ac51f42638b52098a199c2cd12cd0c9664486d6860f260495a414ba20246720a3c14b20ce0c1c0a388f91cc60ccc85c83250686040c2ff8603038621044d9836513c207cc87a43439cc6419c1838f7b064b0c943a785f507190cce3018147068642e42ff9067060e23e44d984f90e9e0e7c1b289dd08c637642fc83331fc10d0e0a3814b21720d0c2a29067060e23e408184a3136613e473189a9058217fc1b290f486871514833830711f226cc27c846306ea46043f087bf0781052e8338307028e23e434483172172265c0e180330bf217fc30189a10e9e267c4d98999073e16a40a593af133615447c04337874a0124138425d89e63b720a3c3372172180c731906703860c1c0a385ff0e9e17e41998335076a07ec05d82210686346c12e81f317da13bc5f043378c060cda1a1c35120cd0cde2eb833320ce47dc7f0835123f1) (ReplayFast.packedGroup 6 0x186c56140d58e02170c26693e50c4e10840fd825f04b608ec12c86511f620d3476390790ae619b463940c18092148a021c61b0bcd0036118805d09c62462004c00900860034379869b284e361c17940098086003436c80ef0b8617e40608ab5142207ec34f82131336203c1518775001208c2060c6d901de0edc2fc800d0d3e030406a861b20ca203c3ce82cf057e03c206ac00d01aa045435d81cf21ca24320e7c6bb0db200344c1869f0b8607ec077805d1de6345208ac6d9001a04544c1869f0b8607ec07783b71c1a0c14486805d048e345c1508a6a822b1b6407784e91c1a0c1448684f9055629da06ac00d130603042d48a2701aa1a6410388110bb903c6379869b0d120452060c5f915ce010c00686d901de170c5e38a7b03e207ec4fa80f1054600260048d8c80db091489e40438d3617e4006869f0b8607ec0a382f9052e01b477988b3132a37a44c1899b13ea073c4d5400d9aba003406082ab0085030617d800c8083450c020400d8182170c70f8319220e41541549281001902ae70f8266801b1b642e18319220e241c70f823f015630fc1fa800c847f170c883834a81831b6407783b7120e093c12b9357047e030400642578aea190495e424f876e095c06e824e84af1a6c1558d9c81830edc060424f89124f4493540c19c3e030478040439c1a010c32084d12579010e70686d9008630fc8b785150a1a0032021d0d70086329a11fc69b0d120adc7188f0505523c4405789d300db1aec0a3400d97121a6c12a808f09d21bcc0068ad716ee2cb45db8c1d0f2a47044f3400d81de023c5c4869b04aa13a400688970066093c8f7861b14220c6411f9054801b03bc0068379011e2e2434d825509d2460412387e503de1e7494389aa801b2e2434d8255124e17e435d800d12ca01b447c4255828e383a060c69b0d12446c7e9850d0aea3c9c17580c105dd094e279935a849f0de432d86c308ad07de34f824683eb13cc12340ef971203bc0fa82e50c062e1a0fac6011d962fa20efc86707e903be0778b5d03be18045c141df95462dac3b18a370bf62e1448392a306f62dd2077c0ef15462e0c3b18edb146d05e609486a508f6157403d85790aee0b9c05e40ef8c022d7206bc3b70115031608184b280f30bb466a4077991e315409d8c7e80eb03a453e87fd202901ce0bc8075105a1ac434888bf0be601dc0bc8075105a0b8c35886551dca01cc06288f304ae21c203bc17900ea20b43588691117e1ad4772807900ee22247f4888109ee0ebc43c407780ee03160bc8075105a1ac434888bf1fd203142fd82e480ef05e403a882d00ee1ac434888bf0d6a3b9402488eb09e217ec46d407982f201d44168ee500f2231c0bc8075105a1ac434888bf0bee05e403a882d00ee1ac434888bf01ae1ad40248fe911a213b446a40d782f201d441686b10d2222fc31b8f27018b05e403a882d0d6a13dc27886b10d2222fc42f8e5916ed01e60bc8075105a1ac434888bf1dca22247f485f71102377c43c407780ea20b40bc90fd114101d6446878302f201cc03b807510ea379c45d838d1c4d01d606b81df00ea079403c88bb07322f4a03cc1df01ae07d403ac40702f2128c3f58795100e01d403c82d5059e03fc33186650cb203bc45d85cb1bda0dc436380c50a5a22d206bc1df0f2a22b406b887503ee4acc02488a083ef05e40f28e27117607d60f7886481af1e0c0bc807300ee379c1cb80d71175077e0fa81f7049e094c456836903ca22341ff8795100e0b3c45d866303be40fa129c8ad06d20ffc4eb864d177d093e0fb927f115907de12a81f710ea07943c182e300e601dc12782a3071a21820fbce2702f107d63e6878302f21a0403c807300ee0e44458854903ea07dc71388830c3a094c20f8817053e117c35f8ca711e507de3c181e5072e21d20fac1f703ca07d20fbc1791c4e22ea0fac79503ea223495988a083eb22340bc88b10f2a308c16782bf117605e435681f703ea071c1b480fd0c0249e4045439780e601dc6b443918f9a0e5c45843818d5a1282171c8a505c605e41c082cd1dca0d4c463438191760b8c0bc85f3257622fa171c8a5105a0e041c8839d05c6095645d878300e601dc43a8de70c36485c12a439d917622c40bc82cd06a61c0c3e691470cda19ac1cb88c7189222b21cbc07900e618648204391872220b21cac52b00650e4688583698fd601d403c8368870320b41c081790d5a0d4c3e5438d90ea1fac3ca878300ea01e4039807703ca095416786c70c3a1994456852d27f20ffc45a438187021a2c3f5807500f2231c38180a9006614ac8a388b487031e541c08875111a228498b886487031be43f5807500f2290c85e836991623ff445a40ef915a03bc458436186c60ffc322911283ff1a0c89f4179918607fc1b088a502f221d40398077111a219415181eb15823be20bcc3690702354418c817920a90e061c0838586324d1a1c0cb1f1c0d0da658f83690de602641c08e53011e22c445a807500f21b047fe87ef0d06210c45643818bfe22ea1b4c8c706324d2447786fb1ca6023c04c803306d20e0446e88e30d0a20f430c85ff11d90e0645688b11e86180c4534369916a1fa403a80790a56231a1b0d33b03fe0d84448887300e602a444c85f9117e16a412b886086c31e240de885906d221d4054836086d322c42ab8d3086c3)) (q (ReplayFast.packedGroup 6 0xf429e8c6c810f00f42ff8b61136614f4525822d169100f61498a9d16ca0a4c1578b6105ca0354078855d05a6007c04384df06320c9c5e6803d06660ffc1b18645177d00f60478b65000620b43f587dd007a0cbc8094333811e000c41687dd0f2a201c55f8bdd17ce47ac7bf84ab04210cbe0478b65000620d4400882d0fd61f7401e832da0962dda194c48d0ac634d48ee43278aba0c6404c8df9056201a433589d704de18ac19389a702223fca193c3130141021e5b280030e0637d46fb808705620adc31580ce810f297c52b8a5b1892021c52c42d38092137a158c2b11bc503c65b2829301aa0abc001882d16c203ec078804914aa33c452d40f196ca0a4c06a8003105e20b45b0868101f6023c388861901e22aea06acb6101aa1532157c003105a2d840bf85ed01aa06f448c4107840a041a149c04f0115086e2ef801c832f241c00e413da0661272083c31b014d039605d8fab047644747289242803b42c400e8107011e004c35186f50c52398437481b10abe013c7d9907d0526329c266845f22f61ac441a88011d2a1b1423d83370279007635190b10dea18a4374855f009e3984196831b21ae04a400188370f6620d4400808f002603945bb8b4d067a0a7c653845f090a00742c740e5a1620394077c4ed0065039607786a30dea18a4374855f000620d440090b1011e039422f813d8b1e00ca072c62921ae387c07240ef809e42c404780ef1d2a04f2077c0132162013c35186f50c521ba486b8129000620dc3d98835100220b43f58807011e03bc5a680e1110903be31481e307da013c2af81971d2a004c2af86d9006603bc276858f08be329c16989c914924e6c5e241df8c7a0fe20c4c4f1043504f6001882d0d02205c09e8f351cd2487a09ec681102e04f479a40af8aae37e2027c01b0555004e02783690025013e0098e2721d645ca009c6f90652004c0df835303bd007627b82e480270c5c68686f9009e02bc19380130cd219c492e86e51bf6183c00e834d1d8e112c6e18019011a35045ed4013815e013c1a980b9031206ec0094189862e15740df818880270d4c02780af01720c5c68686ad019a004c1ae404f83860d4c37c804f03760ccc35186ed0abe01f4047907f006502be1a986ad03760c3c0df83170df20d5c157832f07de43b42ae80af0179013e1a990a1037e06ec1938317009e44ac5fc8f2d280e01f488a404f837e02d4027433380fa0cca057c0af1bf218cc334866b0dd2115480d404f8c664902009c013009d0cde3568f2717fd0cbe86c90f285b34b6c19b42cb8df21bac4fd8bf883131be4870925d0c662fe4375401ba4fe006c300836901522cd475482d904b208ec653935703f20cba0bec0031af103e62128650803749fc00d40e58dea454c0728650803705f42ff8369061602a42f9860101f22f4c00d8e8b22863fea07cd0c319aa0884908906b2835006e5e98e270c0217fc2f980a90312001407c801b10de0c6404582710dea190c2c3837e803700145cc820700362c7459484630595062630085ff0632062489d4369966a3c148b9434b920e0aaa17dc31d1ec50bce3608fba8267032c220813285df07c402142ab855641741b786290dea0bbc1cc931e85df3aa42d98a7f0ba90aae15586291d521bd416c81f90b0e41ba155d05d1d522bc4054860105562f4c17790f3194d0aae57882aa85df108c6dc933704810b8e001882d0d02205c4e88f08843713dc5bb40d786461ea409940378d5a0b8a001c0d7006e1ac435a8ee500060bbc6b2818304350bbe34881bd22b9000e06b80370e021ad42748ee50bf64f942dc8627116e0bbc4b082fb200211fc69e800305e50bee2b788b70c4e16e49f287012582381c1d9847f05e7213425c90aa85df1a3424885531aca069c5d588f706d9035e85880378d5a00dc17780d7006e0bbc35886911dca0bcc01b838105dd0bce3008bf685df0bbc02486b50d621a4477282f309ee0bec2fd8a8b02fe313217dcb6102fe297a179cc4302fe2a12177c6b50d621a4477286ad17e217ec7584037806e00cc61f8e1f03f204a435a86b10d223b9427684f7202617ec47382ef1e66121465342ef8d5a1c2c0bf8a7085cf0b845bc40378d6a1ab401984fb1cb200da171cb7f09ea071a12eca3104ba28fc17182e684bb0de450385c327e61af412e809e85cf13c443b84a3011e00cc38a8bdf0d6a122c2468a33106a28dc4008f85007d0b8e5038a3106f221dc2518863148220ec7728a33105a11fc0de87dd013e00fc71d8aea85c3287c550413d827a194c32f8e9885570fd415d80ad0d4618a474a882921461b1493e407380e63e52143c073050d0aa60398e96854301cc170429780e63aba133c0730e6d097e03991ae84af01cc8a6424580e61cca008c073002108fe0398706842701cc39e41cf80e63d1a0b7c073100504ce0398e6a822b01cc38640f181f62d644ba8b5a81ab03542e186ad13660ff40f781ed022a2af43fc813315750356078876301aa1a342ab90ad206103c606a8115057203c206ac0d5026a170c17281cf158e2af451087f9157611fc10986b3157e05bc1ff901f1045084e2e182e5158e3b94416880714422af407d80ff1faa282c30d85cf095e3bb20e7c1cf1dca20b48cc810316b5073e09a85c305ca2f944b08103261d04560248a0a81ab035454640f18ec6) (q (ReplayFast.packedGroup 6 0x31c029868919fe33346858031050e33e4175830f061604d419d82ac81f7046406e80a1005601a4368868b0da61a341cf842f1c060d7c203801f1da64b6c16c80bf02ca03ec63c878d04e63d0208cc0dd014200f4015845f00d21a2c369868d19c204641cf835f1d661f9c23f82d901f503760508079033200aa05fc5eb044d02160508079005602fc651808509b23422042c06919c6028401e802f00561a2c34683bd1a020e7c217844d1d66498c203847f18f632ec1138084817f19a4336811b0332139a050c3d1005501e6015802f00f202fa042c1f3010901e603c847b090603741a240798d161a24346803d0262028423f859f073e01e467741318da21b4c3658145029e1d7c192405f818e017a05fc6690cda139c01583cf005e33cc03486890d1a326466b819b0c8233d413d8449017e04d47cc40bf80a601a466b80c702de1c6c0e78e290da21b4c3658e8f238e097c6578325017e0012096c24b1df501e61de8ce8805f19a4336802f09ce00ac62f83cf033100be01586890d1a00bc03c8c670b3e0f94291407980d2317436986890d1a042462a80eb26ba4234629827118b2092c5418161090600f2017cc5f02a205248dc402b80f200bc62b802b09b2319a03cc02f005601a436586510ed604c409681c502aa01a4344803d07aa0f2c6708d0919de33fc220830f00f200c41758ccd19f2067413c822904cd04b603486cb0ca200bc098802b025a071626c8d04825b01a43658651005e04c40978249025a00ac115803d0a2639f40e2820e845701a43658651005e04c40158155877603dc26c8cfe826319a43368c9f1e2a00f407b83bb193503c60348cdf18ba04ac66e402f823601a436586510d1619a4344866d1e2a1794302402d80d22632015c6690cda13a4015811b09cd00ae034802d00561dac0658c5c805b327c0168109191900b6075868d005e4f24016402f829233b2016c0690da21a2c36986890d1a42349ae8ced196e10ec138831307de262a015c6cb0da213a42d286890d1a00ac6348c57088216340848c5501d605149e493fb26ba318c1db823718a500ae01783bf005a08ac3ea8ed70ed200ac09a944127aa397c9f580f102aa053463f40f18d161a346748caf18ea07ec210809927fd00ae1df803d09d201a4334868d0cda139c084802b19ae1d9ca2180eb211a00c40e88cae805701a41df86cb0ca21a24187807905ae00ac0788c870ada3212015c22700561892016c069077e1b2c32886890d1a338c651802d19e60c3c084807905ae04c46488ccf211a043465d402d877e00f42fd824519e604d40348ce30d9605241808c91234e00b41568cce848b19bc3448cf306160bac1769338805f1a2419d802f194633cc0a6831284571634220868b0d1a11b423583b7077e0ee42039416805f1b2c36884e90b4a1634019402b805a00ac0178c83030231c2113c227045631641148caa845708ac62d422780d231746568227197d0746115923483331a24346859f1c3504fe0348cad018e1a247b68061195604d409d8caf061e0bb4649411980d231741de8cda80033214061800081f700f434681892871036e06d8c6300763162078c68b0d1a052418640db806200bc65940bf80961ce2034c0db00d219bc05f8669023102fe03480db0cde03c403482ed01f604d406d8689017e070c05040bf8bf602fa07dc0690d1203ec09781c681f719bc06d806901e30d441a4903a80d3036c1a880bf0bf600f432180db03a21a2c03481fb0d121a346578cf513160b3420084f119de036c345806903f632bc15d83f50146134467986db0692339a05fc0bf0d161a241ec8604817f02fc06dc06901b619aca0c82bc817f01a407880bf01f603c4334866f023304641a482f6823301a415990b681f71a2434581fb0d1a0c3c62f8caf000a262c0528007044e0b344f59109133d02fe0dd80bf01e201a414f864d01f501360268f6a81f71a2c344868d03f60c2c86f8605000a33b4657851313160294017822711fe39f400e862522ee028a05fc0f100d20a7c368868b0cde1b2c344868d1ce24ce40fd8301051a4224a138eab1e0e361c05f86050c860edc78e83ab12f23bf400e931f131632d43f389a5196503c607883d50d161a2430240f1851601a4110821d002e008485b866f0d1a1d9c08c8fd72059035693f85570632441c3809031056219ac034862b201502be2a8809907f60e1c21c4075920e022a020c56300e900f601e8040810f186c2cd404180822d8a01ec5f90079010602080d516cd010616989b3007a1bec07886891bf602bc07885d7010e01045574087807a17fc5b080af01e2021c2eb80fb00823aec5cf4041807a17fc0a39293062a0adc72e8041218609d2057c03d0df603c434489b3015e0b9401e86fb01e21a246fd803d0bfe2d8404380fb0e12186407886fb119a2f5c14e82af0092138c5ea892d0506031408187550f5e1ff409f833f0112460c2c98199063e159412242e5807a17fc5b086fb01e203ec1728abb1ca62b8c55e42e5870a00f2169c03d0bfe07945b085a90df603c4043868901f6388430c8dfb16b10abe01e868901f62a3c38486191bf62c4a14ec695040e0b0418e8734845b0c747b240f1936603c45b0822d1416021c07d8262845b00f42ff808701f62d8414e8a3081e317fc01e40d59d9600f2043c0871462) (ReplayFast.packedGroup 6 0x308490989e681a7203c3ce92bf05a9028604281f10142203c3ce90ee814330e40254085813e012c050808500fa01140698b770c0600f44f881f30061034e042807d00960c6404d86bf013e180c01e89b909f200c4100934717f5031e160831d26b1030e27c803c810b021453c809f0096030c27485110a0e00f40fb8a6a8187028453b8085013e012c53c8603007a1a7c0fd898309f201749b08d1681430cec0259095010a028404f80bf009621fc53c8603007a1a7c0fd898300ba143419593611a2e13cc535874f073611fc1c540bf8bf2012a050d33b0095026e0258b8900120112042c5ff009501e6301804a808b0114025cb8700f22e2400e834b170601e45c38b89003a241c1a580850bbe012a042c079170e2e2400e89070ec628da03fc1290d4a038203cc07900022e1c03f81a523da28dc0428b8680e301c495a407f80fe28dc5c38079010b4c5455140798db201e203fc07d00fd020604c838f0c0901fe00091ed003601fc5c1808f170e000c41687dd0f2a201c34786bf154600cc5ba82110ad613b47bf866521d101fe00d8b87000620b435f8b8315462dac4ba8b7480f31f2c5c140778c321afc7b7820b03fd01c618e879680c7000403140698b9a00f2031caf9044501861bc803c80bf17fc5e240578bfe2ce2026c6030079012e508817f15c901162ff8b82806307bc123402f83da3fe2016c6830c3207fc6fe8b1b1c461c5c331927080571eac3fb821304ae015c16d401f8ffe31f42c940018002007c016802f005613a40008e2b0ecd00b603486cb1d3900ae000802d01b20fa4000807102b600ac000402d803e01a43658650803f00b400f802f90320002016c3d9000100ae0ae8cee803f1904000801f07d634b400c8e8c803f33b4677800101ee0f6467483b900790006000802b0abe01a434586d30d961a24346801f0bf60f44328861f005a3d448618c5904d2262c00e8060805b01a4365800107a2194401584590cd600b414d942f2502007c7d1834718bd00b601586690cde3d2400f800107aa319c03486d30d961a2486f835722be0c3a00fc00107a200041ea83cb003e33fc6828031005e32e4016812b00c6340a017c06919c200042fd83b70d161b2c0fd81d304863ddc666401f800201a41e586cb0ca200ac34586d3005e007c01480db1e1a01e40fd401f805e0424000806907960f542fd876b0d96194400f802b0d161b4c022871b0e92017c0fd81d30486013403b807900963c3203cc08101320234703857f041901de0348077190e323475f8c8480bf00bc02f806380d21b2c328861f0056157c34586d30d1218a430582691316018692480a280bf00bc08480010796007c01586d11906324c09d8f73194a452c0bd843a808b00041db80690d161a340308135027601dc64b830d03a204fa017c0690d96194430f800107960f5400f86d1086601e4022810900d200043b583b70d161a3401787d51dae017c0308063026a01dc186822680bf017c06d4079800200ac2af86d10d121a34047854b0706302a022c0010bf619ac8618614805f01a4000876b076e1a2c01781fb0486017c026804500020edc0348cdf245e3372026c001076e01a4026405f821201a434586d3005200c478681811915013666d8f77198d01167bb8cc9245e332a017c0690ed6036c113804501e200bc00083b7044e018c391870f0e363ad43a48c9d196a332409d8f73021a3d6490182ad19520b5c6698cf7067641c2022c001076e01a43b580db044e018c38d8eb50cfe336c6288cc71966326c13b8f77240604ec126805e805f00041db80690ed6089c03187250fb21c6c75a868b0d1203c49178ccb196e327c13b8f772406043409d805f048635bc4c5401f89c200aa000c01f007a00bc00080450b2e00aa022c0690d960112000c01f007a00bc03486cb0002011632880f719f9000600f868d0d1200f401781090d162ffc91683bd00020e7c1a28c8b01a646ac536804500f1000600f803d005e13a4346802b089e04241de8069009a322c643842f1c023acc93185d700020592026c01f007a00bc1de868d0d1204243458bff245a46ac03f402f805e00ac2cb801f0212315401e804d18c6313c34586890d1a023c9168bff0312237c177807f94da011404c807980d21a2c3698d36808b01a4369804524ad013600f868b0d1a04240268c54805f007c01e80690d96194463283b901ee318a00fc01f005e319a00fc02b00d21a2c3468459003e00bc6708cff073e3e5c1af8e0109c2101c63c8ed325b6328464780bf025a32e2017c4d10055007e0158069003e1344670401f807a0eec03f802b08b201a4368868b0da61a3403c801f08fe1344017808520b6109c8fa85d70bd631e466680c3013632e2042c02b007a0eec03f807909a21904685827b080e1a2c3448d0306b618142eb87c8805f1904017407f805613446824079806a00aa017c669059601fc73e402b8232037404280a1007a01e4017802b0d161a3407d858b08fe121c1cf80c7077a19a433786890cda139ca148109029a322c10180eb1d4a206c0e19424818f190406380530cd219b4685827b0892139c0a6820319f2067436d8fe5039d03ee08c802b005e028406e80fb0c8201e4042844d02361a2c34483b0823700f433486890d1a19b41da84e70bae17ac08d83bd27f604240a48c8a8237))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc887845302ea401410c895f05e903960dc8e59037a023c00e8003105a2f7c41a88010b26117c3ee81b300124db4074803d11c20eb410680e5250104ce0478b4d16ee05845bc907f000620d44008593106e1ecc16b801d067e0d0413c819d02d623a409987a9064505ae00188370f660d0414f88351002164c22f882d0d7e412c6788009220a00fc5b4416196f2023c5bb907f0abe000c41a8801003a05fc43e8a7526a6412c4428009041a4132077c003105e06f472c801d011e1a0436a8319030e05dc077817f18961c440b2803305ce000c41a8801105a1f740b04165806613b417040ef800620bc00e808f0d0230143888b7901de000c41a8801105a1f7401981618b2641fc22f855f202200242b191dd1cda305a0aec3750079056e08a83190512299a0aac70301f1019e835823b00cd054618b805e81f30c6408a4001800203e2055c0010155053e0008320829300043c04145800237e209fc0010a3904c600081d6825b00048a3412b800241e2092c0012475046e0008ac48233000428d4115800245c2086c00123d90426000822281f7000481840f780023f0a07ac001275503c600093be81db00046fd40eb8002420206ec0011b99036e000913681b300046a440d38002193a05fc001069d02e60008f808143000436b408b800219f203ccd210c2203ac189816a80af00c43568057003a022a03ac54f0011015e01886ad00ae0aac045405780621ab403a403180ae00c401e804b00f2021e00091ed034901e604380a1035613c494f8e7b00f249d2050c01d15262cdc98a8a24810f1a4c0d580871e420b9a043c6930d6220dc416801d153e17b417d8a6880f32a442f68a228063012c0d28087006206ac03c409da3a6045203cc07d034e3f6c03c4031807a012c0188b4d06f213c40d280870ae2026c35681ab073e20245da809d0ae2143c1988c2f1ba902762b88311066230bc6de409b8d1e1a4c5884087807a012c018800900ae00745a684f11c3a1f8c41a90231bba2c4202bc04b034a015c08b810f035601f403cc71f17e625aca0987a280af012c6b281a4809700c401e804b00ae2c3c55b8079179213dc03e88ff231501e60188057009600f42ef86ad066235cc72c85030622250c27e8dc080af01e402b804b120e28ea03cc04b1cb2090c025855b00ae01e404390371eea138437740878d461354042c62923a901e603c8001010a021c85a9228810f000424880850d4619e482d8294810b000435184910de101e600086a30922156c81b8fff0342139c087835f0e8250bc33e9401013a07848224057972e2c0c02b807925324a3a03cce590095015e581831d0062015c356804b007a06f41888331147601e448c84fd13b501e618e82c11e6223e427e928e80af01f4025c031007a012c5a98057037a062202bc01d1ae63bd4026404b803a00c401e913300962bcc018803d2266012c54a8031007a44cc0258ab7007a44cc947404b803a012c02b89292312492c4a14057803a013441b87b300ae2d3445e8b3080af0074026882d0f2a4a1c581404b803a01e2018c03d009600c40dd910b059a004c02b8079968a25bc8848c3080af0b348998013009a20b43ee831700ae2574488819112ae157402fc0012039015e34782cd2266004c02688351002015c0048e7303860cb202bc00115b501368118cbc80630b340188013172d00c60e182cd0d5a013402b830f253201f4811882b1bc21ab401e839f0a46371c0188bfc80af00f40e18e590312000401e81c3204620ac6f0882d0fba013416687030062451c6078b7712b60022026c1bb00021ab418780f480970b34553403180020c5c38182b7123a45c4004c03100122d3a018c03100f200f402f804b028e141c0478085009a17fc0438c1f00ae2b941ba82c104a5021e03c804b028e141c01884070bfe0e7c01e8377010e07ec34f86bb1b2d021e03c803d00620ddc02581470a0e101c2ff839f010e118c34e84e9009a4a4c35d8dd9024a02e42ce408780be00ca042c09b010e021447c409b809601348638926810f012c2ff8085006201e401e891901da258a042d0c70095017e153804a8063017c01890b9009500c65fd804b0bfe301c03c8acb028e13a401e90c712a600c44ef405f83aa012a026c04b0bfe017c0258079009a0c0c01e90b9010e2b94565899b109220343e0808515ae446c130818d0065021e000804d062e2e0c0438d3b16e9021e025804d1372051c2748079007a00c4863809e810b01343b6804a80bf012c2fc8b84809b002403c8ab5007a012c4e4804d127e02145e184f9010e017c5a64087801202fc55a88cb0096156c98d807d258e141c1b88a4901fe46ac0ca8bc4810b012c0428009017e01e455a88cb263601f46b28371149203fc8d58d39178902160258009139201e401e804d127e2ad45a684f300bf00c402f404d8d7a012a022c033011e13ac258400995460214026804b008a00245c4869f018d0216043853d0109021e022804b00122e24026808701361864042855d053a277a04dc0450c32012c636855d0bf23022043c6bf0d0e08b2042cc6d00950136025804d0d7a2bfa026c045013e0134042809b0d7e1a1c043861b014226e42ad81f10c363be48a887b08143162c35f808f26a2279a026c0450066012c2fc809f010a07c402580a101a603640fa804c81b3) (ReplayFast.packedGroup 6 0x364325831904e209a40468edf1bd20a443fd40d9811e23f499f899681af1ab40268313003a00c4013831916ee17ec325827104d23b7c8618de913de23e40b989dc810700740048a61010502be56a904b0065020e00e8003106a2004416802716ee33c460181532095013601383ef0e0600c418a80270b86020c057861901ae046402640d7800620b40f2808301ab02bc1048cf116ed02be0138b68810707940188027000620b4041803d015e0dec18a805f0a7a035400e8ad50e060adc18a80031056378408a81c303760024019833912390356013933f037624ba057c8070a02172c2e785a90c324e7a041c031062a000c41687dd100e009c1f781e500be14f482f85cb0106198492a4083900e14042e78619159102061bc81d8804f020c01381ab000620b40f2850106e2466407f803105622852013c0270062170c05780810aba0c6404c89d71faa034c1f840af806202bc2ae83191d463f54069823d021604448d040af93ae00c2013c027006f170c014402780621e9404181ab000620b418c855d222a026441b87b30fd61ab40e38037004e466407f8103031e058c0cf80af118209bc11d847118ee05b41f680d5072a0022057c29f017e0362013c0310f4a020c01b868f0d5a071c18c855d222a07940f78ea3136e39cc0048393015e08f40b68026806f020c0d58003105a00c435681c70f4a007418c855d222a1f745bf8037020643e40048393015e0ffc06b849e81b30d045a640d7847a0a02041c031021a00c418c81ab000620b42e1803301ae1b6488380811542020c09e8008810300c42e186ad0101035e01980310356000c41685c30d5a035c004808301b22b84040c2b90101036676d803081af3b6c1ff8099237e03b418c889f0c8a0d8a041c53f09da03a203fc1290d4a20a2018c5c300621df403dc70300cb0c5c2ae80a0807f14d40044031807e00c4032817f023a312c0198cf1146500fe08d803180ca05fc0188003106e1ecc01f807b148201fc517407ba1ae222a01fc065006204743f587dd010611ec3d28003106a20042ae807b02fe00cc51a84ed065200fc004408380ca05fc0188003106a200401e803310ee097427b8a350106412c004406581ae00c46af886308fe3054032811d100e170c06c861b0bda2ab44e880e505c2208c2a0800881cb357c23f8c15248e4f4c2d340d984ba28d415c912881af019401e8031023a201c06c80d70bda097451982e110920ae451e40d98ae20362032c03100ca15c40bc80d98d4a0492032c0310d5a03642858d5f08f2120c75693d30bf606f438085571f9207040778ec1041a0c4c25c905913b2019206cc031000620dc3d9811d01ae17b406c81b703820d0414f8877041a4162018c11d0b8600c40d285fb0356039406b85ed143a05f441b87b3067e036208ec5c3105a213c0018031034a06f424185fb0aae1c040d580e52656039c08e84e90b4a4aec2af915d1736395a08ec003274103be38081b70382402c6c38af681cf155c38080a103064e42072c01d0ae23ef411c921b08aa455c88140d98436035c3b18a2e81af035c15c8a9f01ca145c1b880d881cb00f41bb80d9a5462aa206bc0d7153e0364570837b0a920ba206cc9d10a920b8206bc61b140d032e27d859322320d0482580cb04f241fc0a0819d0ac2035a068c9a51c7902d616b811c8137186478140538c021e9434080090136014c0de8957121236ea029c09b00121b0430085050f4a1a0461b871114c6014c484409b8ab614143d28193019a1782029c0090c021e9442887ed2012044c24586730cee23240928c16809b00740048003105e1a046dd82e322d6207c2a08afd13b900a60dd8029006206f406885131cb2007402986710b724cac6b9809b009a2d345e48ab7161e2eec89682c121aa157c454409b805200c40de80d11cb200740dd8d730135014e02981bb0d5a00a401881bd01a2396400e81b903660cc46b9942f02ce4a0411d8a7f0616013447f8d9480a700a40de8e59037602d40dc80bb0ff600c4068800900a600746b9804c813700240268053803a2d3404d8bc9210a2f42026c03101a2007419f87b1105e01346b78fd8805306ec0de8e59003a06e40d98003106e1ecc0778053005213a40c484ed007a2d341a08b79053e0b840728499075a0362072c12f0d564d7c27383ad0aa23c4c355823b029d03660d981bd1cb204bc029802901b206ec2768b4d003a000c41b87b3037203bc1a0829f067e2de418d84e90d564d7c8e590c32282059410a8e8281b306241d7803c80a706f40194029836606f40dc8e59037603bc0998003106e1ecc41a880105ae0074047859320fe1104014805311e22f441a0833f0196057a029c0ef037a06e472c8003106a2004047907f0abe04bc355904b00123d849eb8551221e144c0ab8453134e086470b827c8053000c41a88011cb206f4047859320fe11042af88330f7e20b43ee8807025e1aac09a80e52096159c0048fdf1ec212649eb8551223e443c289815706ce036401e8453134e009c23283791d260f0c139802924b6198424780e700a60aa42e581e9052d03960dd8e59037a023c00e800320fe05fc41a88010b26110441b87b305ae03944438a530682022419f815f84f2067406b40e5837206ec72c81bd011e007483f855f025e1aac0d980e51ec212649eb855102be)) (q (ReplayFast.packedGroup 6 0xd605b85fb006a44f2036c5fb0c5e1bd44fc8e1f21ae17cc2fc8f1b000202dc85880831cf20024360803d053e0c6c0368f331c8a022404a8e2306ee024205bc6f501da39e405b828d0d4244f426684db01e102de73c806d0c5e1bd4328847309020bf2059c0951c41024e231803c812337f4032405f803618640004047838606ec381831500fa011c9fd8523007202840e3803d06d203b490080931a5e01740104047837e011c11d81b51e0a25b2023c31500be3c1415b836904da09a402380b302aa0242059c0470856483423440b18bf6025a000c001172902be000815a815b00047be40a780020d0a04bc00117310256000898a812700046f9408d8002488a045c0011f5902260008a66810f0004668408380023042040c001113901e60008b5680d70004600406780022b4a032c0011765015e0008aaa80a7000456f4051800229ca026c0011739012e0008b70806f000451f403180022c1a014c00116f9009e00088c48047000457a402180022702008c0011431000e4f68001804e000c18c80010d5a004478282b70e06019409680cd1d0608ec0df81b5017a083423a401180060c64008855d0132441c009828f01a609c4786920d2151005e04c80ed0aba0c64323864501ee11f2009c09901da0c641b0401180060c6400b80090042008c0199107002230dc00992651ae60b5c5a98013000205f441b87b3106a20043ab868f00223014777856300062dbc065899d126e00f40898b7909da40bc2058e3c8047043400140218006005c0048011002600046268af30d2201f46188e73005225ba00bc01100262e5c00183190aa2441c086800100221a3c5c98aa700664aec41687950042157c03e801716f2079427692e31a0e443c49b4021800200445c992bb105a1e5400980030aa22a9c18c91070d5a212c924831b1ae6187c7d58021059e0afc2bd8a51014e3ccc8618e828043000c0f28017863204542a8857b14a23ccc0334003804e00040088b930006005c013803100224aec4168c2b154d000e013800300222c0a00bc027002228ea001c0130d5a1f2c00880170aba054400188370f6620cc3b9882d0f2a00c43568aa714762d4c98e932f05464f8c15f8106802f004c0088c05002e000c417868116de28ec7c580b0803b1e9430240178ab6054435680130f96005c3d28020802f1ab400987cb000620d4400882f0d02005c004801d01ce00cc179887b182e008c48484fb2095008e008813500a5007635680130f96008200bc6ad00261f2c01086ad00261f2c0088c05000620b4018868118c2039c0198037102e242427d804c802700043568013003a065c01180170d4a156c02786290252021430281e30f4a04942988c6100d603c403c40178046065c00e855b00021ab400b8117009e18a4094860500d609044f94023803a01440cb811a80434034000c0010be600442fd804a8003000401080232166280c487402380020084163825b099a189c38090a5109900062f98003105a1e540108023099a015c15f80110002096404082d1154d020607f8fd48003008c01082c9058e4f940b48057012e189c7a5867b0d5217cc04083190001020636686cf04e204c461e40578046189c7a5800900420b2416393e502d2133415f867b000620ac6f0882d0f2a1aa42f98031006603d46f790a5048217ec9c080b7007a05c427b8081123a1b34367805681030044544931d15e5015e16482c70172411c04a4023804219ec001882d0d5217cc00886810046015c266862701ea4e04602929b102d015e02b80210be6004415f8003105a1e542fd864b007a02040f28033059e2fbc567408186324f9445b802104e2024c1b393d280af0c6405085512165008e2f980368043008401183190b72036c00485e9003a0374354808b0916000c41687dd0be6004402b855d013230f407f80331dc238fc61840578042096c011c0210b7217a406d86a90116122c011803300ae16e4a1786a9011602b405b85bd043218ec72092d480af15543138701109a02fc72440238b72002400e80030be6004471f8b96804316e4354808b20024f9200ac021002a008c05940518f4a015a026c011147646c45a940378022453a018c011137a009e01386ad06961f2a013c01d2585007e2af863100110046008807d006100460188087002204340184011800620b4403803703ca0134013805101362d2c013803703ca000c416880700a2026c00e8b73006e0144047868f000620b440381e5013620dc3d9883510021f743ca8027006613b40448081153e0b3c28088ab058a0b0c1be837300221f6400f4051800620b401b81e501a900de001882d0fba014401e803700123874013882f0d02424c5b440378b86009c028839f007a00c418c804d0d5a15440958189006e03049b083130172429a028c031021a0074047802700a22744041941113de2e044f24083803a2972028c027011a186404189b5153e00c46628003105a1e540fe81ef06e20b3c15f81b31dd603f41068fab00a2100a046c01d076e009c001882f0d0200248498b730d02000c417804d212620dc3d98835100220b40138b69153e26d40198b4b12aa40bc0fe808901a1020e356801d004e000c41a8801105a1f744178681011a0024041909302a643e40578103038d0236018802706320454356804d0626023c66280d71702) (ReplayFast.packedGroup 6 0x365c01f8d14806f00042ff80030062079401b80a3026a009c01081470dfe070c9b084d1130a01142b180ae808b0e7c6e48d2b007f01741b2403780021bfc01f4031800217fc0138021073e0c5c37f8031002623e401b8d97000e00fe0758d4c806f00042fc85ff0dfe09ac0fd8e911a4a0adc8ca4031a18e0002014c563009d008e2af856300a2416c01f40218c06000200dc103018a050a00bd0e30001004602e8230801b18640064001804e0002006c0b92429000601480570022040c0e3805700a6000400b830100da000c045808f23b2011c00687111c8e017c167401180ae000c00b80470116014c04791d9001a029a000c003002e011c00087cb03f5000600b804700060084029808f0062008c00886bf006e011400082630162006a018c031006f005c023805e8063005c03d8cb100a6023c0228017008e00340258029006200da029c1c3002d00c600080ad0119006e029800d245a01a200bc057003600c4047801723b2000c006808b005200cc01b86c90f3a0194033802103d601fc300800080cb000c04590cf0cca4c74010401b8062023c00b800d0006022c010801b000201cc03f403180ae02a4000801700621e6440580ab00ca461c01b403180f202a40008017001a02ac032803703e200c4167880f07510196380814480631ecc059401780f200a402b803100ca012c1bd801680cb0dc493f92d1010500c61b891d9001a00c402f801d000207ec030837b006606f40e383130206358c05580fb031606bc0254031806e000c04584e5038e151440b877100be413c4518031057e008415192f906364ce410293e280bf007404a404d8212023a024c2070dbd00360068049003a0222024c00d00be012a00bc01b000100360068109063202fa006c0450002186c01b8003001a011402680290066157404280ed01320c640328049027e10e432291f105b10036001804d017e005c02385fb012e01e40108031053a003205fc0450002186c01b4017808a000430d8037008a02fc06e847b002e2efc756918d1f56504a05fc47b0b822efc726860d1d4502f6013808e815f0c5c02880a0810f057403ec06723b901d668a8d75026e358a024c075086d009e03e80af03f60124057802700fa3964001910b0622021c19880951b2902de6be8dcf027638ac69340af82420a4c024c507004e1a7412a84912049009e01385ff004e0a4c30080278ab6009c057818320a9009e0578117021e012467d8389004e3b62024c1511cb2071c0578049012a07ec18991351a2a017401040afa58e0004057861b0922442c02b81f126ea1ec403c80b39df20082057d2c7009200da055c0450aba00040558619009502ae028853d0006022c0008683104e02ac40583ed27ca025c02b92a7004102ae2ab800301160004341853d107a1fa42ad804d006649bc014408d86f601fa042c53f00ce0102040c0811b95020e03080008027004c4a540819ba2149c6c2407f8d0608d2039c083000100f61dd803c80b7016c01e405d80ba00f2035c4f30079019e275803c801314e4004406587fe0022028c5510011013e24c8008808b000c3e5403580aa01ca009c5c312a10036040800300460074000861b0c320044033810d056203b404c801300663034004800d0d8e02040209281124500760018b34801b01f40294003803a013c094800d0676000c7248ca68007013c09480030d36021486b8f3c803b000c30186f5003a1a6c01a84e30155007600185ff0632007470f910706aa013a00ec0030dea03b4301800d067642c46e94003806a42c404b804f000607e400085a9003a128c047804500ca02ca022d0b1003a128c047800d009e000c0fc804502521a9437a80af0c52435c07080850012078c3d7855f091a0fb4294401d808a013c00181f9000200d4035861b003a0142035c003009e07e404a8035012e013c00181f900ca42c400080450b52388400e808e808b013c00181f9006a025c044804b008a0196000865f00ae00dc05692ca808b013c00181f9006a025c85880010b52025471085470065000e85886f5003603b448380f9000202340228b7700a6000c03540458dea03e404680ed0036000401a809715c6012a006c00d00f2013c094845d004e033a006c5ff001a0c64883804501e6013a022c00d120e1bd40768603007a019448f8319022a00245a6848d18da14f401a90b1009e01fc55c8ab10192011203fc07f1d262bac271894080ff1f844058b550ea22d2a032c00d120e2d3437a86030bfe31b490080ed007a1a6c8588ab717920194275837508c6376412780b7128500362ff804f05f22d4c02782f9136242c4019800d0bfe180c027812905f202f431481e307da435c47f803d1a8e02fc5228e4900fd02fe909880d101e1f8c3ce931d05aa19945a580ff1d2615749638b4c801b1bd485885ff0c06013c09482f9017a18a40f183ed21ae23fc01e8033132628246a392131562203c03f8775053e003205ec03516a9019603285ff175d02e61bb803c8007080400140b7984a2d4a048c1490769013e02786030d3600d4055406d858200c2027c06d1db6013a036c6a321ae18a4155804f006a021473081b10c0a11ec653828d20fa077c165404f8096013c000806d0042020e0f7805680db000430c8035012e4c3402b80010042470401840358dea01b401a862f0ca1))) (q (q (ReplayFast.packedGroup 6 0x1afc1838699058216a43438035100e1e544128751006e12340148855003e25fa01ac0010d3216a4018c8110bb100be0fe881110d900b603085a90006270c0f78030802b018425a803521e900364c8801d001a2a9a007c02100d500360018aad004e0084022806d001e008c48c805d001a00b45078add002a484a016c00d0042003c011891900ba01b40308a0722460056907802e801b009c010800f008a003400a919b0632013200ac0270046246456e806100d61afc04b8b150c320162006c0210d7e025c00a800d01da2a7a00ac02715421504014400f801e0154013800f0b86005c00a806d0d7e00840228097008e0c749418697109e21443ee881310da2b7403080510066029c031802d15a101460138add00fa017a023c097152e1afc00680ed1521003e01385c3002e011402d808f008e01b4007928300a2285a023ca05008e2a5a02dc1bd00290146429886c8057072c04e4017808a005c0008b92802f00044df802b0002005c04b80510c32016c076808a80b7005c000802b00a2186404b804b00b303b456840518d061afc028831d1eca015629e80b680a30004032402b8002005c36c803d00a2021403d80b101661a5c16091c10f261e7c16e828505be37843cc87871016186c000881d0892066c2e486210bc600ac11982a504a10146000831d0096285c30d80df03da30d43d787ad0466201c6f085e30b91012e0f780c6807b26840408071131100660228b42802f00040228b048003008430f85d7002e005482d80190c1e00040d040178042005c2eb91288073009c4db40178076008400e8097002e009c0a2853d137a2a9c02e8b7900d6006a00bc0170042175c30f905b0c1d005e30f803b0042008c04b80190d7e009c18c8145034200e429e8017007a012c4c88aa100ba01ac270811e807b02e4030803c809716a4025810300d646047a687e110163e2407689b48097003401ec0ed16d100ee011809e806f1d4416080350b52170c7c485cb006e129487f4037a1ea03fc0f280b11faa023201ac6c70952129c0a582d08063076c9594025803a01a2000c14d0001008e0548000803301fc000401785d6000200ac0830003000c01b8000801346ac003c103013d001603086f68003011400380170012028400e801509b2134401180310002009416b804b076a00641ac806f1a4a344c6958d11007601540cd80e3024e1d2c11f81cb039a00148618d1c8063345400084608047108400083b4802b009400a801d012e001c00b80090142009c1f09061073e27dc67284071a2a008c06580eb017e02bc10e82411a1e347c6f48d2304fe1e32011c017004e0074050839f13ee3f52003c0170142008c02e805b0062001c01e801d002e002448c80a109b213440008e0100960ed46bd8dc91ad60d64210819b01c6365c0f3803480631904091402380b2005c00480a1004e136426880311fc24a2404b801d11f2270c210864d1ae2008c03a80eb1ff62612018c0170142001c01e803109a237244e18023006500c600b80a1001202ac7004001804a02ec0668000804b005c26c80248053014405b4025808a005c05080c1006e024c001801d004a0bc44e186bf006202444c38073004e023c1b288171b2e213c4c280a501624894011c029004501ce00e8003002e0e7c03984bf11f202240648c6e8123007404b82431ca602dc1cf8365030a35ec6928d6b026e3a1c0758d56806300940608093003a025c00b81fb084248341218e5306d60d946928d7b006209946ab8e87026a04dc8468d6a80633f8404b8090804b00dc00e8025084200c2048d1610ca100c600b83b5001202aa012c0370182024c0128de90c9a001c00b8099000602446eb803118350096110821f017600941da40318062030a049c55d080e03040018097003a02dc0fd80d1234e033c056809281a3034410f80251fc10346001801d03f6025c060864d019f00140448de9019236d46ca82770f1a03ac6aa40c19de6005a049d05b1c0210ca018c0930062030459540b58006270a018c0310169033601882fe819700c40d640c980623852000c1dd0001030e0188f56818300c461740bf80624e1205bcc6d000102ce0188b9a816300c447f40af80623922056c0311b0d02ae01893c081530c1400040a78a420002050c5110001026635b8000812f1bec000409580622d32046c0311389022e0188bb0811300c4198408580622ae2041c0310611020601889ce80ff1aec000407b8062293a03cc03117a101ce28f800080db00c454d406980622d4a032c03116a9015e00085ff00ae29ba02fc0510289015e0288c6c80a70084033404f8042030a023c0010d7e098c2ff8a948027128c0de808e800f000430180068013145400040078002439400090e3000217fc0038dc5004e011c00980450aba416c26880090869001e00080270d72001c0768a86801305d400440078002011c0ac8d990bfe001a025c3b5004e4a22004c0810011011e0008047009606a40c18021016e061435c80a0809700040108027223613646e7806b01862dda023c135008e00dc018800126c206b46168e35034617f40ee4047826a3c5c79d93611ada35f409c83eb1b9d00c600081470d7600c2022c5f9000100fe030822e806f446c0004031800242e400080210bf217fc0138031026a00dc9b0803f03f6108419a403f873e) (ReplayFast.packedGroup 4 0x16b42d7879f054100160108004801f009c00680130022001c001801d013e00b4047800f16f2310c27780150035003e01382430d2a00040078b77009e0ad402b400f801e009c04780c50ffa00cc8258028805b04340084013800e00b2008c027000e003400980b5005e008c001801d151225bc5bc80790146040c15182d50f321dcc0108010805f004c05a8007001a00740018a8900f2382c5a24013800e004c016c01d1379004e00e802d000e2c0c00680130076040c017800700621ebc77c8a3a806300343ca82d503d64fca017c01d000e01a2016c001000e00341608207221a009200fc2c1063a0122009c007004e00745bc4007800e00bc00f8027000e00b4009861916d1004e013800700260034017802d0d7e1c245b48543005100be0038038805b009c00389b7012e03b4003801f804e02545258a348027001c009401580420172009c02700062dfa003c0130046003400380148027000c00f8b0900021a5400680130b52008403081fd006100560068013004216a403082988027003400988f90206003c01686c7004201848ce880d0fc6005433284b4805b003400988f90006270c01080010d2a16a4030806b23021f8440a85d88027003400189c30d7e025c00f802315c626a400982ef01da25da00fc021001a01840168001005e)) (q (ReplayFast.packedGroup 3 0xb0498c8e55044a4432009c023002e00340028061002607bc0258015037a02f200ac6bf001a000402180771456004459340138d7e008c0068001135e21ac1608eb70d2e4c649418e55221a00f4082810104ee213c014802b0a8212342d586168023025c076400f804e2dea003c0010031001602280650003001c012801d005a003c011800d0026004400380050d2a000400f8027012e00a45988b3b0ac61b7442787dd01da2c940108086800b001c002800318850016013800716f2014c0138097000e2de4047800f004604d400680130022000c0148b4503920b04082810101da00141038699091a1b0425886670fb6) (q (ReplayFast.packedGroup 2 0x25c410b80090016244c05e8969005201dc033804112b10026004800c8023001c030800d020600440148001001a46ac51e4011801a040c00380010a8200fc4df400780022e4a002c00d0002008c0028c4d168e02d403091c103de1e64183880b1516026c0088c18800b008c00680050002005c00989fd000e) (ReplayFast.packedGroup 0 0x21003a01140018001001d000e001800d0002001400380610022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30739 : (runProg 6 (evenMask 217) (s30739,get4 s30739 0) p30739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h78 h80 h84 h90 h93 h99 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z5182 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1911 117),Z5715,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 (R u116 Z2704 116) 120)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5293,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2072 120),Z6106,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z450,(R Z4762 u84 84),Z450,Z450⟩,⟨Z1426,(R (R Z5424 u29 29) u93 93),Z1426,Z1426⟩,⟨(R Z2266 u43 43),Z6618,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5063 u84 84),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1735,(R (R Z5559 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2441,(R Z7254 u28 28),Z2441,Z2441⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5210,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1949,Z5763,Z1949,Z1949⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u7 Z308 7),(R (R Z4315 u29 29) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1183,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z515 u43 43),(R Z4793 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1574 u29 29),Z5454,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2287,Z6835,Z2287,Z2287⟩,Z3355⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1760,Z5588,Z1760,Z1760⟩,⟨(R u80 Z2499 80),(R Z7578 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),(R (R Z5234 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u7 Z335 7),(R (R Z4404 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z6409 u28 28),Z2180,Z2180⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4831,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5493,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),(R Z6891 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3413⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5616,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7737 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3658⟩⟩,⟨⟨⟨Z163,(R (R Z4127 u84 84) u90 90),Z163,Z163⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨Z2031,Z5994,Z2031,Z2031⟩,(R u57 Z2945 57)⟩,⟨⟨Z387,Z4552,Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5381 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6518,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z596,Z4867,Z596,Z596⟩,⟨(R u65 Z1692 65),(R (R Z5526 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2403,Z7082,Z2403,Z2403⟩,Z3447⟩,⟨⟨(R u65 Z854 65),(R Z5141 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z5667,Z1859,Z1859⟩,(R u116 (R u99 Z2642 99) 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5195 u90 90),Z935,Z935⟩,⟨Z1925,Z5727,Z1925,Z1925⟩,(R u117 Z2758 117)⟩,⟨⟨Z270,Z4251,Z270,Z270⟩,⟨(R u71 Z1158 71),Z5302,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z6130 u28 28),Z2078,Z2078⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z466 u14 14),Z4773,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5430 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),Z6690,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5068 u84 84),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1740,(R (R Z5565 u29 29) u93 93),Z1740,Z1740⟩,⟨Z2451,(R Z7491 u28 28),Z2451,Z2451⟩,Z3534⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z976,Z5216,Z976,Z976⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,(R u120 (R u117 Z2853 117) 120)⟩,⟨⟨(R u71 Z318 71),(R (R Z4376 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2143,Z6270,Z2143,Z2143⟩,(R u121 Z3059 121)⟩,⟨⟨Z522,Z4807,Z522,Z522⟩,⟨Z1589,Z5462,Z1589,Z1589⟩,⟨Z2316,(R Z6844 u28 28),Z2316,Z2316⟩,Z3373⟩,⟨⟨(R u71 Z745 71),(R Z5091 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5598,Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,Z5239,Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z5852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u7 Z341 7),(R (R Z4420 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5363 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z575,Z4842,Z575,Z575⟩,⟨(R u80 Z1640 80),(R (R Z5509 u29 29) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2365 62),Z6896,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3422⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨(R u99 Z1846 99),Z5632,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2582 u52 52),(R Z7745 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4160 u84 84),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1124 u118 118),Z5267,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),Z6018,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z398 1),Z4585,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5397 u90 90),Z1372,Z1372⟩,⟨Z2242,(R Z6538 u28 28),Z2242,Z2242⟩,(R Z3258 u125 125)⟩,⟨⟨(R u78 Z626 78),Z4884,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5532 u29 29) u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2423 u43 43),(R Z7128 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩,⟨⟨Z868,(R Z5150 u84 84),Z868,Z868⟩,⟨(R u116 Z1863 116),Z5685,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 (R u99 Z2647 99) 116),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5200 u90 90),Z942,Z942⟩,⟨Z1934,Z5736,Z1934,Z1934⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z289,(R Z4263 u90 90),Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6158,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z477 78),Z4778,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1445 u84 84),Z5442,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2276 107),(R Z6738 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3327⟩,⟨⟨Z705,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z705,Z705⟩,⟨Z1750,(R (R Z5571 u29 29) u93 93),Z1750,Z1750⟩,⟨(R (R Z2477 u16 16) u64 64),Z7517,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5223 u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1965,Z5778,Z1965,Z1965⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z324 71),(R (R Z4383 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5341 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2157,(R Z6363 u28 28),Z2157,Z2157⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u107 Z535 107),(R (R Z4816 u29 29) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1601 u93 93),Z5467,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2332,Z6878,Z2332,Z2332⟩,Z3380⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5603,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R Z1098 u30 30),Z5245,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),Z5923,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨(R u71 Z363 71),Z4475,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5368 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6454 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z582,Z4849,Z582,Z582⟩,⟨(R u80 Z1649 80),(R (R Z5514 u29 29) u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6926,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3428⟩,⟨⟨(R u1 Z825 1),(R Z5127 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5642,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2589 116),(R Z7760 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4187 u84 84),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1128 u118 118),Z5272,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2057,Z6046,Z2057,Z2057⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z422 65),Z4689,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5406 u90 90),Z1378,Z1378⟩,⟨Z2256,(R Z6555 u28 28),Z2256,Z2256⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z651 u93 93),Z4897,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,(R (R Z5540 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2430,(R Z7134 u28 28),Z2430,Z2430⟩,Z3509⟩,⟨⟨Z882,(R Z5165 u84 84),Z882,Z882⟩,⟨(R Z1894 u53 53),Z5692,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u99 Z2658 99),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5206 u90 90),Z961,Z961⟩,⟨Z1939,Z5746,Z1939,Z1939⟩,(R u62 Z2789 62)⟩,⟨⟨(R u78 Z293 78),(R Z4291 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1174 71),(R Z5326 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4785 u29 29) u90 90) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5447,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2280,(R Z6808 u28 28),Z2280,Z2280⟩,Z3341⟩,⟨⟨(R u7 Z722 7),(R (R Z5078 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R (R Z5579 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u80 Z2490 80),(R Z7526 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5228 u29 29) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1975 u118 118),Z5821,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z331 71),(R (R Z4396 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R Z5347 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2162,Z6386,Z2162,Z2162⟩,(R u116 Z3114 116)⟩,⟨⟨Z550,(R (R Z4821 u29 29) u93 93),Z550,Z550⟩,⟨(R Z1605 u93 93),Z5482,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7693 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z3995 u29 29) u93 93),Z141,Z141⟩,⟨Z1103,Z5250,Z1103,Z1103⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5974,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z367 71),Z4508,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5375 u90 90),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6498,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3211⟩,⟨⟨Z587,Z4854,Z587,Z587⟩,⟨Z1659,(R (R Z5521 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6996 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3441⟩,⟨⟨(R u65 Z847 65),(R Z5136 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5661,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7808,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4207,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,Z6086,Z2067,Z2067⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5419 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2260,Z6586,Z2260,Z2260⟩,(R u126 Z3294 126)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1726,(R (R Z5545 u29 29) u93 93),Z1726,Z1726⟩,⟨Z2437,(R Z7248 u28 28),Z2437,Z2437⟩,Z3519⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5176 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z5707,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u116 Z2697 116) 120),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5192 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R u116 Z2709 116) 120)⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2073 120),Z6114,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z456,(R Z4768 u90 90),Z456,Z456⟩,⟨Z1427,(R (R Z5425 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u107 Z2269 107),Z6658,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5065 u84 84),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1736,(R (R Z5560 u29 29) u93 93),Z1736,Z1736⟩,⟨Z2443,(R Z7322 u28 28),Z2443,Z2443⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),Z5211,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u7 Z314 7),(R (R Z4316 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1193,Z1193⟩,⟨Z2136,Z6222,Z2136,Z2136⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z517 u43 43),(R Z4797 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1579 u29 29),Z5457,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2294,(R Z6839 u28 28),Z2294,Z2294⟩,Z3357⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R u80 Z2500 80),Z7584,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5842,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z4415 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R Z5358 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2183,(R Z6410 u28 28),Z2183,Z2183⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4832,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1635 80),Z5494,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 Z2356 62),Z6892,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3415⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5625,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2560,(R Z7742 u28 28),Z2560,Z2560⟩,Z3661⟩⟩,⟨⟨⟨Z164,(R Z4131 u84 84),Z164,Z164⟩,⟨Z1110,Z5261,Z1110,Z1110⟩,⟨Z2041,Z5998,Z2041,Z2041⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z389 1),Z4559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R Z5390 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2234 107),Z6522,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3247⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z5527 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,(R Z7085 u28 28),Z2404,Z2404⟩,Z3491⟩,⟨⟨(R u65 Z856 65),(R Z5142 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z5670,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2643 116),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5196 u90 90),Z938,Z938⟩,⟨Z1927,Z5730,Z1927,Z1927⟩,(R u117 Z2761 117)⟩,⟨⟨(R Z271 u14 14),Z4252,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1161 71),Z5306,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z467 78),Z4774,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5431,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z6698,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3323⟩,⟨⟨(R u78 Z695 78),(R Z5071 u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1743,(R (R Z5566 u29 29) u93 93),Z1743,Z1743⟩,⟨Z2454,Z7497,Z2454,Z2454⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5217,Z982,Z982⟩,⟨Z1959,Z5773,Z1959,Z1959⟩,(R u120 (R u117 Z2854 117) 120)⟩,⟨⟨(R u71 Z320 71),(R (R Z4377 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u107 Z523 107),(R (R Z4813 u29 29) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1597,Z5463,Z1597,Z1597⟩,⟨Z2319,(R Z6845 u28 28),Z2319,Z2319⟩,Z3375⟩,⟨⟨(R u71 Z746 71),(R Z5094 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5600,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u57 Z2515 57),(R Z7592 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5365 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2188,Z6430,Z2188,Z2188⟩,(R u126 Z3200 126)⟩,⟨⟨(R u80 Z577 80),Z4843,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1642 80),(R (R Z5510 u29 29) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2377 126),Z6897,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),(R Z5120 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5633,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R Z2584 u52 52),(R Z7754 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4169 u84 84),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1125 u118 118),Z5269,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),Z6026,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z415 65),Z4587,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5398 u90 90),Z1373,Z1373⟩,⟨Z2253,(R Z6546 u28 28),Z2253,Z2253⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z629 78),Z4887,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5534 u29 29) u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2426 u43 43),(R Z7129 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩,⟨⟨Z875,(R Z5151 u84 84),Z875,Z875⟩,⟨(R u116 Z1864 116),Z5687,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 (R u99 Z2649 99) 116),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5201 u90 90),Z943,Z943⟩,⟨Z1935,Z5737,Z1935,Z1935⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z290 78),(R Z4267 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),(R Z5317 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z479 78),Z4779,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5443,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2277 107),(R Z6754 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3333⟩,⟨⟨(R u7 Z716 7),(R (R Z5075 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5572 u29 29) u93 93),Z1751,Z1751⟩,⟨(R (R Z2480 u16 16) u64 64),Z7518,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5224 u29 29) u93 93),Z1023,Z1023⟩,⟨(R Z1971 u118 118),Z5782,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 Z325 71),(R (R Z4384 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5342 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2159,Z6370,Z2159,Z2159⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z540 u67 67),(R (R Z4818 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1602 u93 93),Z5468,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2336,Z6880,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5606,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7648 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u30 30),Z5246,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5954,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z364 71),Z4476,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R Z5371 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2221 107),Z6470,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u80 Z583 80),Z4851,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u80 Z1651 80),(R (R Z5515 u29 29) u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2386 126),(R Z6961 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩,⟨⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1851 99),Z5652,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2602 116),(R Z7765 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u120 Z2059 120),Z6050,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z4691,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5407 u90 90),Z1379,Z1379⟩,⟨Z2257,(R Z6558 u28 28),Z2257,Z2257⟩,(R u126 Z3291 126)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4903,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1720,(R (R Z5541 u29 29) u93 93),Z1720,Z1720⟩,⟨Z2431,Z7158,Z2431,Z2431⟩,Z3512⟩,⟨⟨Z887,(R Z5166 u84 84),Z887,Z887⟩,⟨(R Z1895 u53 53),Z5696,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u120 (R u116 Z2693 116) 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5207 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1940,Z5752,Z1940,Z1940⟩,(R u62 Z2790 62)⟩,⟨⟨Z296,(R Z4292 u90 90),Z296,Z296⟩,⟨(R u71 Z1175 71),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6202,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z3045 121)⟩,⟨⟨Z493,(R Z4787 u90 90),Z493,Z493⟩,⟨Z1553,Z5448,Z1553,Z1553⟩,⟨Z2281,Z6814,Z2281,Z2281⟩,Z3351⟩,⟨⟨(R u7 Z723 7),(R (R Z5080 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R Z5580 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u80 Z2493 80),(R Z7527 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),(R (R Z5229 u29 29) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1976 u118 118),Z5822,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z332 71),(R (R Z4399 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R Z5352 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,Z6390,Z2171,Z2171⟩,(R u116 Z3117 116)⟩,⟨⟨Z555,(R (R Z4824 u29 29) u93 93),Z555,Z555⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R u121 Z2547 121),Z7708,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩⟩,⟨⟨⟨Z157,(R (R Z3996 u29 29) u93 93),Z157,Z157⟩,⟨Z1104,Z5251,Z1104,Z1104⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5978,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4511,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1362 u28 28),(R Z5376 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6502,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3231⟩,⟨⟨(R u80 Z589 80),Z4857,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u1 Z1666 1),(R (R Z5522 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6997 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3443⟩,⟨⟨(R u65 Z849 65),(R Z5137 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1856 116),Z5662,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2635 u52 52),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4212,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2068 120),Z6090,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),(R Z4756 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5420 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2261,Z6606,Z2261,Z2261⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u78 Z683 78),(R Z5060 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1729,(R (R Z5546 u29 29) u93 93),Z1729,Z1729⟩,⟨(R u107 Z2438 107),(R Z7249 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3521⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5177 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z5709,Z1902,Z1902⟩,(R u120 (R u116 Z2698 116) 120),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5193 u90 90),Z917,Z917⟩,⟨Z1919,Z5725,Z1919,Z1919⟩,(R u116 (R Z2716 u84 84) 116)⟩,⟨⟨(R Z268 u14 14),Z4232,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),Z5297,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),Z6118,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z460,(R (R Z4770 u29 29) u93 93),Z460,Z460⟩,⟨Z1430,(R (R Z5426 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6674,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5066 u84 84),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1738,(R (R Z5561 u29 29) u93 93),Z1738,Z1738⟩,⟨(R u107 Z2444 107),(R Z7357 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5212,Z971,Z971⟩,⟨Z1952,Z5767,Z1952,Z1952⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z315 7),(R (R Z4371 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1194,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1194,Z1194⟩,⟨Z2140,Z6238,Z2140,Z2140⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z518 u43 43),(R (R Z4799 u29 29) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1586,Z5458,Z1586,Z1586⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5087 u84 84) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨Z2501,(R Z7588 u28 28),Z2501,Z2501⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5236,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2912 120)⟩,⟨⟨(R u7 Z338 7),(R (R Z4416 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R Z5361 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,(R u62 Z3182 62)⟩,⟨⟨(R u80 Z573 80),Z4838,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1637,Z5498,Z1637,Z1637⟩,⟨(R u62 Z2360 62),Z6893,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3417⟩,⟨⟨(R u80 Z801 80),(R Z5116 u84 84),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1844 u52 52),Z5626,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2579,(R Z7743 u28 28),Z2579,Z2579⟩,Z3663⟩⟩,⟨⟨⟨Z166,(R (R (R Z4135 u29 29) u84 84) u93 93),Z166,Z166⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z2048,Z6010,Z2048,Z2048⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z392 1),Z4560,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R Z5391 u90 90),Z1368,Z1368⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6530,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3255⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4878,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1695 65),(R (R Z5530 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2409,Z7086,Z2409,Z2409⟩,Z3498⟩,⟨⟨Z864,(R Z5147 u84 84),Z864,Z864⟩,⟨(R u116 Z1861 116),Z5671,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 (R u99 Z2645 99) 116),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5197 u90 90),Z940,Z940⟩,⟨Z1928,Z5731,Z1928,Z1928⟩,(R u117 Z2764 117)⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4259 u29 29) u90 90) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),Z5312,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z470,Z4776,Z470,Z470⟩,⟨(R Z1443 u90 90),Z5433,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2274 107),Z6713,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3325⟩,⟨⟨(R u78 Z696 78),(R Z5072 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1746,(R (R Z5567 u29 29) u93 93),Z1746,Z1746⟩,⟨Z2459,(R Z7512 u28 28),Z2459,Z2459⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5221,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1961,Z5774,Z1961,Z1961⟩,(R u120 (R u117 Z2855 117) 120)⟩,⟨⟨(R u71 Z321 71),(R (R Z4379 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5339 u29 29) u90 90) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u107 Z526 107),(R (R Z4814 u29 29) u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1598,Z5465,Z1598,Z1598⟩,⟨Z2320,Z6852,Z2320,Z2320⟩,Z3376⟩,⟨⟨(R u71 Z748 71),(R Z5096 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5601,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u57 Z2521 57),(R Z7593 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,Z5241,Z1089,Z1089⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5856,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u71 Z361 71),Z4469,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,(R Z5366 u90 90),Z1296,Z1296⟩,⟨(R u107 Z2216 107),Z6434,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u80 Z578 80),Z4847,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1644 80),(R (R Z5511 u29 29) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2380 126),Z6898,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1848 99),Z5636,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2585,(R Z7755 u28 28),Z2585,Z2585⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4172 u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1126 u118 118),Z5270,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z6030,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5401 u90 90),Z1375,Z1375⟩,⟨Z2254,(R Z6550 u28 28),Z2254,Z2254⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z632 78),Z4888,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1703 65),(R (R Z5535 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u43 43),(R Z7132 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩,⟨⟨Z877,(R Z5155 u84 84),Z877,Z877⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,(R u99 Z2651 99),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5202 u90 90),Z954,Z954⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z291 78),(R Z4271 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1171 71),(R Z5321 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨(R u126 Z1541 126),Z5444,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2278 107),(R Z6796 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3337⟩,⟨⟨(R u7 Z719 7),(R (R Z5076 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R (R Z5575 u29 29) u93 93),Z1752,Z1752⟩,⟨Z2482,(R Z7522 u28 28),Z2482,Z2482⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R (R Z5225 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1973 u118 118),Z5788,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z4391 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5344 u90 90),Z1222,Z1222⟩,⟨Z2160,Z6378,Z2160,Z2160⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z546,(R (R Z4819 u29 29) u93 93),Z546,Z546⟩,⟨(R Z1603 u93 93),Z5471,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2342 u125 125),Z6884,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5607,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2541 121),(R Z7688 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),Z5247,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4487,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5372 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2222 107),Z6478,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u80 Z584 80),Z4852,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1652 80),(R (R Z5516 u29 29) u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2388 126),(R Z6992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3433⟩,⟨⟨(R u65 Z843 65),(R Z5131 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5653,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R Z2611 u118 118),Z7772,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4199 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5276,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2062 120),(R Z6062 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),(R Z4751 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5417 u90 90),Z1388,Z1388⟩,⟨Z2258,(R Z6566 u28 28),Z2258,Z2258⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5057 u84 84) u90 90),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1723,(R (R Z5543 u29 29) u93 93),Z1723,Z1723⟩,⟨(R u107 Z2433 107),(R Z7205 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3515⟩,⟨⟨Z897,(R Z5167 u84 84),Z897,Z897⟩,⟨(R Z1897 u53 53),Z5697,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u116 Z2694 116),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5208 u29 29) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1945,Z5761,Z1945,Z1945⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6210,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z499,(R Z4789 u90 90),Z499,Z499⟩,⟨Z1560,Z5452,Z1560,Z1560⟩,⟨Z2283,(R Z6819 u28 28),Z2283,Z2283⟩,Z3352⟩,⟨⟨(R u7 Z725 7),(R (R Z5081 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5586 u29 29) u93 93),Z1758,Z1758⟩,⟨(R u80 Z2495 80),(R Z7530 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1056 117),(R (R Z5230 u29 29) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4400 u29 29) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),(R Z5353 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z6398,Z2173,Z2173⟩,Z3120⟩,⟨⟨Z561,(R (R Z4825 u29 29) u93 93),Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,Z3390⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨(R u121 Z2548 121),(R Z7733 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5986,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4523,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1363 u28 28),(R Z5377 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6510,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z590 80),Z4862,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1668 1),(R (R Z5524 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7012,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3445⟩,⟨⟨(R u65 Z851 65),(R Z5138 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z5664,Z1857,Z1857⟩,(R (R Z2637 u35 35) u52 52),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z6098,Z2069,Z2069⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z436,(R Z4757 u84 84),Z436,Z436⟩,⟨Z1392,(R (R Z5421 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2262,Z6610,Z2262,Z2262⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z684 78),(R Z5061 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1732,(R (R Z5549 u29 29) u93 93),Z1732,Z1732⟩,⟨(R u107 Z2439 107),(R Z7252 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3522⟩,⟨⟨(R Z913 u84 84),(R Z5178 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),Z5710,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u116 Z2700 116),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z5194 u29 29) u90 90) u93 93),Z926,Z926⟩,⟨Z1924,Z5726,Z1924,Z1924⟩,(R u117 Z2757 117)⟩,⟨⟨(R Z269 u14 14),Z4249,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),Z6126,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z462 u14 14),Z4772,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1439,(R (R Z5429 u29 29) u93 93),Z1439,Z1439⟩,⟨(R u107 Z2271 107),Z6686,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3319⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5067 u84 84),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1739,(R (R Z5564 u29 29) u93 93),Z1739,Z1739⟩,⟨(R u107 Z2446 107),(R Z7358 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3531⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3840,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z973,Z5214,Z973,Z973⟩,⟨Z1954,Z5768,Z1954,Z1954⟩,(R u120 (R u117 Z2852 117) 120)⟩,⟨⟨(R u7 Z317 7),(R (R Z4375 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1203,Z1203⟩,⟨Z2141,(R Z6254 u28 28),Z2141,Z2141⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z519 u43 43),Z4805,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1588,Z5459,Z1588,Z1588⟩,⟨Z2310,(R Z6843 u28 28),Z2310,Z2310⟩,Z3372⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨Z2507,(R Z7589 u28 28),Z2507,Z2507⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5846,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u7 Z340 7),(R (R Z4419 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5362 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z6418,Z2186,Z2186⟩,(R u62 Z3191 62)⟩,⟨⟨Z574,Z4839,Z574,Z574⟩,⟨(R u80 Z1638 80),Z5502,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2362 62),Z6895,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3420⟩,⟨⟨(R u80 Z809 80),(R Z5117 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u99 Z1845 99),Z5627,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2581 u52 52),(R Z7744 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨Z182,(R (R (R Z4136 u29 29) u84 84) u93 93),Z182,Z182⟩,⟨Z1116,Z5266,Z1116,Z1116⟩,⟨Z2052,Z6014,Z2052,Z2052⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z396 1),Z4572,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,(R Z5392 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2238 107),(R Z6534 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3257⟩,⟨⟨(R Z625 u29 29),Z4883,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5531 u29 29) u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2411,(R Z7097 u28 28),Z2411,Z2411⟩,Z3500⟩,⟨⟨Z866,(R Z5149 u84 84),Z866,Z866⟩,⟨Z1862,Z5680,Z1862,Z1862⟩,(R u116 Z2646 116),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5198 u90 90),Z941,Z941⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z288 78),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6154,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z473 78),Z4777,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5437,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),(R Z6721 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3326⟩,⟨⟨(R u78 Z703 78),(R (R Z5073 u84 84) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1749,(R (R Z5570 u29 29) u93 93),Z1749,Z1749⟩,⟨(R Z2475 u64 64),Z7514,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5222 u29 29) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1963,Z5777,Z1963,Z1963⟩,(R u120 Z2856 120)⟩,⟨⟨(R u71 Z322 71),(R (R Z4380 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z5340 u90 90),Z1210,Z1210⟩,⟨Z2154,(R Z6362 u28 28),Z2154,Z2154⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u107 Z529 107),(R (R Z4815 u29 29) u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1600 u93 93),Z5466,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2330,Z6859,Z2330,Z2330⟩,Z3378⟩,⟨⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5602,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z2522 57),(R Z7594 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),Z5242,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),Z5875,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4472,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5367 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6438,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u80 Z579 80),Z4848,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u80 Z1646 80),(R (R Z5513 u29 29) u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2382 126),Z6900,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u1 Z823 1),(R Z5122 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1849 99),Z5637,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2586 u52 52),(R Z7759 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4184 u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1127 u118 118),Z5271,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2056 u56 56),Z6034,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z421 65),Z4647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5402 u90 90),Z1377,Z1377⟩,⟨Z2255,(R Z6554 u28 28),Z2255,Z2255⟩,(R Z3261 u125 125)⟩,⟨⟨Z638,Z4893,Z638,Z638⟩,⟨(R u65 Z1704 65),(R (R Z5536 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2428 107),(R Z7133 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩,⟨⟨Z879,(R Z5156 u84 84),Z879,Z879⟩,⟨Z1893,Z5691,Z1893,Z1893⟩,(R u99 Z2656 99),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨Z1937,Z5742,Z1937,Z1937⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z292,(R Z4284 u90 90),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5322 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6190,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u78 Z484 78),Z4783,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5446,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2279,Z6802,Z2279,Z2279⟩,Z3339⟩,⟨⟨(R u7 Z720 7),(R (R Z5077 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5576 u29 29) u93 93),Z1753,Z1753⟩,⟨(R u80 Z2489 80),(R Z7523 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R Z5227 u29 29) u93 93),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R Z1974 u118 118),Z5817,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z330 71),(R (R Z4392 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R Z5346 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2161,Z6382,Z2161,Z2161⟩,(R u116 Z3105 116)⟩,⟨⟨Z548,(R (R Z4820 u29 29) u93 93),Z548,Z548⟩,⟨Z1604,Z5472,Z1604,Z1604⟩,⟨(R Z2344 u125 125),Z6885,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1818,Z5609,Z1818,Z1818⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),Z5248,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),Z5962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),Z4488,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5374 u90 90),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6494 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u80 Z585 80),Z4853,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1654,(R (R Z5519 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6993 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3437⟩,⟨⟨(R u65 Z845 65),(R Z5132 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1853 99),Z5656,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2613,Z7804,Z2613,Z2613⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4200 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5285,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2064 120),Z6082,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4752 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5418 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2259,Z6578,Z2259,Z2259⟩,(R u126 Z3293 126)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5058 u84 84),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1724,(R (R Z5544 u29 29) u93 93),Z1724,Z1724⟩,⟨Z2435,(R Z7217 u28 28),Z2435,Z2435⟩,Z3517⟩,⟨⟨Z909,(R Z5172 u84 84),Z909,Z909⟩,⟨Z1899,Z5701,Z1899,Z1899⟩,(R u116 Z2695 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5209,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1948,Z5762,Z1948,Z1948⟩,Z2825⟩,⟨⟨(R u7 Z306 7),(R Z4312 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z514,(R Z4792 u90 90),Z514,Z514⟩,⟨Z1562,Z5453,Z1562,Z1562⟩,⟨Z2284,(R Z6829 u28 28),Z2284,Z2284⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨(R u80 Z2498 80),(R Z7568 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1062 117),(R (R Z5233 u29 29) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨Z334,(R (R Z4403 u29 29) u93 93),Z334,Z334⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨Z2177,Z6406,Z2177,Z2177⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4830,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5492,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3412⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7736 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3656⟩⟩,⟨⟨⟨Z162,Z4024,Z162,Z162⟩,⟨Z1107,Z5257,Z1107,Z1107⟩,⟨Z2030,(R Z5990 u28 28),Z2030,Z2030⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z370 71),Z4532,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5380 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6514,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z591 80),Z4866,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5525 u29 29) u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2401,Z7039,Z2401,Z2401⟩,Z3446⟩,⟨⟨(R u65 Z853 65),(R Z5140 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1858 116),Z5666,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z2640 116),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2070 120),Z6102,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2965⟩,⟨⟨Z440,(R Z4761 u84 84),Z440,Z440⟩,⟨Z1393,(R (R Z5423 u29 29) u93 93),Z1393,Z1393⟩,⟨(R Z2264 u43 43),Z6614,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z686 78),(R Z5062 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1734,(R (R Z5550 u29 29) u93 93),Z1734,Z1734⟩,⟨(R u107 Z2440 107),(R Z7253 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3524⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z5711,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R u116 Z2703 116) 120),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30739 ok30739)
