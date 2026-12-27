import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s27854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 1035927976699035702) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 1044912086343516172) (lf 14698537163) (lf 14698537163)) (node (lf 61029808136231) (lf 891820483057057828) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 981870490002604060) (lf 106507) (lf 106507)) (node (lf 129754184655018) (lf 1026940569324912730) (lf 129754184655018) (lf 129754184655018)) (node (lf 53331750363153) (lf 891813891221798932) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941733) (lf 972878686393663536) (lf 1941733) (lf 1941733))) (node (node (lf 14027071633) (lf 981896878281670732) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 720650709586149384) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568218308758) (lf 8191237156723686408214) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105581) (lf 8560289157077627813956) (lf 2105581) (lf 2105581))) (node (node (lf 120409073885339) (lf 136347495497752) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 7453376393276635529224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 7453232291282698944544) (lf 123710025195679) (lf 123710025195679)) (lf 3162411))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 3691372583) (lf 1008908577555415098) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849541) (lf 7231979437793722482700) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143297191) (lf 7453250308979743342630) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 918828891312324652) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 5903588682303826657288) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 8560226080294565445652) (lf 5704933395) (lf 5704933395)) (node (lf 62129856716849) (lf 8560226095687728234544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 891787497707962376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 6272613645666841002010) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 8560262142076933308496) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 819740898920677404) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 8560262102494514708488) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025212121) (lf 7674701306558673305632) (lf 123710025212121) (lf 123710025212121)) (lf 3309885))) (node (node (node (lf 1409392645) (lf 9060286475) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 112157702848584) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 8191029990041315360788) (lf 1695823) (lf 1695823)) (node (lf 62129454227529) (lf 7453340380972290916390) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302673) (lf 981884783653765174) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 6493920521460625080328) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 8560009908611962896406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135255098540210) (lf 999907981276201030) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 126452897808486) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8781397851398063046664) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 828755800259641370) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 2080595991) (lf 1116978477548503068) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 7674512144379207122956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8302034753247350751392) (lf 8560226086891635212320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391821))) (node (node (node (lf 581639) (lf 119855827861528) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1117015860944044104) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 747678904554389524) (lf 14966972619) (lf 14966972619)) (node (lf 16040960171) (lf 8781559997477323096102) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473613) (lf 112159246352456) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 828744803935240200) (lf 1499191) (lf 1499191)) (node (lf 14967054535) (lf 7453277321781414592534) (lf 14967054535) (lf 14967054535)) (node (lf 2023607) (lf 7969903271426765963326) (lf 2023607) (lf 2023607))) (node (node (lf 48929945329673) (lf 1026915279751708696) (lf 48929945329673) (lf 48929945329673)) (node (lf 104465954111648) (lf 972878683709308936) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832853149) (lf 7969885237237047148570) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 954857684640268332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859747) (lf 909820588183601188) (lf 1859747) (lf 1859747)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8412634131997808754742) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 7231889365801174908940) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777123) (lf 972886377069330468) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 1035913685262712860) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1117019159479058534) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 7453340371076686266388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676909) (lf 8560145030894435418160) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 112159246647372) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 7231844327605877866504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 7969885235038023893014) (lf 53332287332377) (lf 53332287332377)) (node (lf 7449862207) (lf 8781560015069509140550) (lf 7449862207) (lf 7449862207))) (node (node (lf 8043618171440365453450) (lf 1008922871206674456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 8560181037701221892104) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 7453250305681208459296) (lf 14967070879) (lf 14967070879)) (lf 3309867))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1116994970222919738) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323589) (lf 7674728317161321299980) (lf 130306155323589) (lf 130306155323589)) (node (lf 8781695141208057757862) (lf 7674638259462424887334) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 1008900883859898412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 828739306377019400) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 828747003898052630) (lf 14295916691) (lf 14295916691)) (node (lf 13577312604388730732592) (lf 891817192172601406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 119856096477274) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276699) (lf 999873890375467016) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 121506840682645) (lf 9150404801462079504412) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276964839556) (lf 5534689831825006821388) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025179297) (lf 7305793446681575456800) (lf 123710025179297) (lf 123710025179297)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 85770966892568) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527831560) (lf 1026937269984591944) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 7449747535) (lf 6125012668180596998164) (lf 7449747535) (lf 7449747535)) (node (lf 7047258185) (lf 7969876236634862157862) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 1026920779927552054) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 7305577260705321746440) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 909809593067274262) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 999910180299456586) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 136348502524016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228309023) (lf 8560054936911655288840) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 7453277323980437848090) (lf 6241869909) (lf 6241869909)) (lf 3326223)) (node (node (lf 6375596055) (lf 8043735265026314502172) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 8781316788803793485836) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746396616225063072) (lf 792724797103849508) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244369))) (node (node (node (lf 1630343) (lf 125353386082328) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 126451354222664) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 936830091722522644) (lf 16040845519) (lf 16040845519)) (node (lf 130857723248842) (lf 8560262118987189125158) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5435957257) (lf 119855827861576) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 7674521149379438624776) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564253847) (lf 891813891356016662) (lf 14564253847) (lf 14564253847)) (node (lf 1693419988264583256) (lf 8191327250706466537534) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 32437673631771) (lf 102259413696536) (lf 32437673631771) (lf 32437673631771)) (node (lf 140749837828256) (lf 7305766411889671651336) (lf 140749837828256) (lf 140749837828256)) (node (lf 14832804045) (lf 765699900402073632) (lf 14832804045) (lf 14832804045)) (lf 3326235)) (node (node (lf 53328528744465) (lf 1035922479140896812) (lf 53328528744465) (lf 53328528744465)) (node (lf 57730333745161) (lf 720652908609404940) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076773038304280612) (lf 909823886718533668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8265123229802647207990) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 7010555458514021908492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 972888576092618788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 666609718516678668) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8560172037099036901396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211023) (lf 8191237171017337569328) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 981901276328181844) (lf 10134659219) (lf 10134659219)) (node (lf 1515703) (lf 7969714090555602108424) (lf 1515703) (lf 1515703)) (node (lf 66526963769417) (lf 7969903249436533407766) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 8191327255104513048646) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 1008926169741606936) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 8191264170624869285896) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 882806692772347936) (lf 53332690018385) (lf 53332690018385)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8265123232001670463546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 7674755338759085572108) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 882806693175001126) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 837769595577647158) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 7674476113383164837896) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 7674539171474529533974) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 999903583229689918) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 1026943869671735392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155454618) (lf 828753600028393480) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765561280206010400794) (lf 792718200034066458) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227913)) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 6124985642184786214924) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890961617) (lf 7453376406470775062560) (lf 123709890961617) (lf 123709890961617)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 100064886702104) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1008926169741606984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 7969687075554907602964) (lf 6375989319) (lf 6375989319)) (node (lf 8121032777) (lf 7674737338654227218470) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695879) (lf 918836587893719098) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8191020976244990836744) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217476) (lf 7231871356900223533078) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974951) (lf 1071971072872398928) (lf 974951) (lf 974951))) (node (node (lf 819742003734659206) (lf 918820090991050776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 7674638242969750470664) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321741) (lf 936849887898239002) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 7674521151578461880332) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504023779) (lf 909818389160312868) (lf 15504023779) (lf 15504023779)) (lf 3424597))) (node (node (node (lf 4899151881) (lf 136348770959384) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964941) (lf 954875278705459276) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 7305658332095684329492) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857051963562) (lf 7453277332776530870314) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9731940489) (lf 123151745351691) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 693629111821877256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577716423) (lf 999900282413105174) (lf 16577716423) (lf 16577716423)) (node (lf 141303956054201) (lf 8191246189211708604484) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 8560145008904202862600) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 909815090625413152) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 7822257256844736544822) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (node (lf 1062977070778040516) (lf 104465953177636) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 9150593966940080570422) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 882806691430170636) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 1044953867785797668) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 94567060275244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 909831586185822270) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 8560181044298291658772) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040911055) (lf 7969885249331675054128) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 765686706262540296) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 8560226081394077073430) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 8191291228506517274698) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 1117015860944044056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 8191291192222633558024) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 999900283084193824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 981896874993221704) (lf 3288653833) (lf 3288653833)) (node (lf 8707800064226900869260) (lf 7305586274501646270484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161895) (lf 972878685722574886) (lf 7584161895) (lf 7584161895))) (node (node (lf 647215) (lf 100064886849590) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 5682263782215928414216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 7305631311597431685142) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1044942878038360132) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 1117015862219309152) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124077) (lf 7674593206973476683784) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 828753601236353050) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 2214846491) (lf 1008892084880998428) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 7010429357724455305228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709622460577) (lf 7969903254934091546656) (lf 123709622460577) (lf 123709622460577)) (lf 3490121))) (node (node (node (lf 1105927) (lf 112159246352408) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1117012562409111624) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 7305631310497920057364) (lf 14027448519) (lf 14027448519)) (node (lf 15638249700) (lf 7674755353052736733222) (lf 15638249700) (lf 15638249700))) (node (node (lf 7600842271574581133446) (lf 1026922978950807610) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1507506) (lf 5903633718300100444168) (lf 1507506) (lf 1507506)) (node (lf 990910679573102740) (lf 7969741119849947774998) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2040055) (lf 8191237178713918963774) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 85769423388696) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243169) (lf 882806691161735176) (lf 12819243169) (lf 12819243169)) (node (lf 6241755165) (lf 8191210137324945391642) (lf 6241755165) (lf 6241755165)) (lf 3293463)) (node (node (lf 14966579355) (lf 1116978477548830748) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 6125012663782550487052) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892579) (lf 1044926379994693668) (lf 1892579) (lf 1892579)) (lf 3359067))) (node (node (node (lf 79174032212100) (lf 85770967253020) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 8412724220483030745172) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 7453250299084138692628) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194605) (lf 7453340383171314171946) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715081) (lf 9060614216) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 7305604282303086018568) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917878626533526) (lf 7305793441184017317910) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410315055288) (lf 8191291225207982391364) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008792731) (lf 123151745351704) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 7969876220142187741192) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 6494001599448057430048) (lf 6376087631) (lf 6376087631)) (lf 3227943)) (node (node (lf 15100813471) (lf 954863182198407222) (lf 15100813471) (lf 15100813471)) (node (lf 120410416455883) (lf 792710503452672012) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757943210180) (lf 127555697704996) (lf 129757943210180) (lf 129757943210180)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 100063074910262) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698504387) (lf 828753600296828940) (lf 14698504387) (lf 14698504387)) (node (lf 65427854647335) (lf 936856480001851428) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 221195) (lf 1008892087498440732) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 1035953266137808996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843385361) (lf 909828289731313684) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941709) (lf 1044936280431722544) (lf 1941709) (lf 1941709))) (node (node (lf 14027202705) (lf 1008918475777507404) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 6125039683181291503624) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8560172038198548529174) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7674755370644922777670) (lf 2105565) (lf 2105565))) (node (node (lf 6862900449933387776138) (lf 1008918473160097816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7674593220167616217120) (lf 15101321423) (lf 15101321423)) (lf 3195179))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 1026922976333332538) (lf 6912663591) (lf 6912663591)) (node (lf 130305886871749) (lf 7453340366678639755276) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805189808295) (lf 828759099599880230) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 954857688331354156) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 630578717038575624) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 8560262109091584475156) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 8560262124484747264048) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 1026940571136852058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 909801896485879816) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189211) (lf 6493974574551758274586) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 8781695132953935151192) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 7527091322972686172188) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 8781623031379431981064) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212113) (lf 7969849211738563002400) (lf 123710025212113) (lf 123710025212113)) (lf 3277119))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 1117004865827602504) (lf 7046733833) (lf 7046733833)) (node (lf 5436465227) (lf 8559964871516177481748) (lf 5436465227) (lf 5436465227)) (node (lf 7584161893) (lf 8560145025396877279270) (lf 7584161893) (lf 7584161893))) (node (node (lf 1433745) (lf 1008906381149601846) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 828743704423596040) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 765694402843934742) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 1044943977549987910) (lf 991349) (lf 991349))) (node (node (lf 30238247673875) (lf 126453166243942) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576148527) (lf 7305676339897124077576) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 7453250302382673575962) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 4228112411) (lf 7822338307344378200092) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7969660049559096819724) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191840) (lf 8560262115688654241824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457357))) (node (node (node (lf 1122439) (lf 119856096296984) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 1035953265466703944) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 792714901499183124) (lf 16040714443) (lf 16040714443)) (node (lf 16040878251) (lf 7969930279830390702118) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957261) (lf 112155286896651) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 7231799291609604079624) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716441) (lf 7674638250666331865110) (lf 16577716441) (lf 16577716441)) (node (lf 2039929) (lf 8191264200311683235902) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 1116987273641295896) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750240546992) (lf 999900281473581064) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101305045) (lf 8560226083593100328986) (lf 15101305045) (lf 15101305045)) (lf 3244315)) (node (node (lf 1318945) (lf 981879282807144492) (lf 1318945) (lf 1318945)) (node (lf 57730333810761) (lf 7305604284502109274124) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930162520133) (lf 1044928579017981988) (lf 59930162520133) (lf 59930162520133)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8265096208204882935862) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 7453250294686092181516) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608643271) (lf 999907975236206628) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 85770967580700) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 666607519493423112) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 7305793440084505690132) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 7305793455477668479024) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 112159515082828) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 7305631303900850290696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 8191246163922941165590) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652382) (lf 7969930297422576746566) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043618172539877081226) (lf 1026937269984591896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 8781541966586139164680) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 7231916398394055458848) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391789))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 918836586081779770) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8560172032700990390284) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 7969786164642314584102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 7231754255613330292744) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 7010456384819777716246) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 909831590682116158) (lf 974947) (lf 974947))) (node (node (lf 46731190509573) (lf 1117012563415990362) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911211163) (lf 1044909887320260616) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 7453205266386399789082) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 121506572181645) (lf 837755297430192156) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 5682263784414951669772) (lf 1630279) (lf 1630279)) (node (lf 141302345490641) (lf 7674728328156437577760) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 85771235328024) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1035944469373550664) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 6272586620770541846548) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642313) (lf 8191237165519779430438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695883) (lf 100064618741814) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 7453151213295266594824) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 936831191234150422) (lf 121510599237781) (lf 121510599237781)) (node (lf 991351) (lf 972891881070067792) (lf 991351) (lf 991351))) (node (node (lf 10256632912558071889926) (lf 136348770959472) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732412989545260630046) (lf 828759097586614280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 855785094605422618) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 5682272791614206427148) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859683) (lf 101166210138148) (lf 1859683) (lf 1859683)) (lf 3342673))) (node (node (node (lf 1677795333) (lf 126452897726488) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131661) (lf 1117019159478976584) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 999880487445233684) (lf 1712209) (lf 1712209)) (node (lf 130857723248810) (lf 8560289140584953397286) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288604689) (lf 119852807815179) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 7969669054559328321544) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667223) (lf 909828289865531414) (lf 16577667223) (lf 16577667223)) (node (lf 1693419988130267224) (lf 8560262132181328658494) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50029725442067) (lf 954865381221548056) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 7453340364479616499720) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 792721498568949792) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 10625473221738958618640) (lf 94565516771372) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99135754527527676485877828) (lf 6125039685380314759180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 107598678076773038304034852) (lf 936845484885409828) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 981884781841825846) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 7305703363693911605260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 972891874627551268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 819749699509993516) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 765696606900404250) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 7674737328758622568468) (lf 114912791199888) (lf 114912791199888)) (node (lf 7584210991) (lf 8560172052492199690288) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 8191075019440519381000) (lf 16711622839) (lf 16711622839)) (node (lf 53332287234073) (lf 8191264178321450680342) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105593) (lf 8560262136579375169606) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 1026940568519524376) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 8560199052099731406856) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 909828290536620064) (lf 53332690018337) (lf 53332690018337)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 981886980865081402) (lf 3288653861) (lf 3288653861)) (node (lf 130305886822541) (lf 8560226075896518934540) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755045) (lf 891813892429758502) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 100060390408199) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 7969624018563054534664) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8191048005539336503318) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 891820490707484740) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 104466155389082) (lf 7231871349203642138632) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610379350219) (lf 855768595756777498) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 990878240020267148) (lf 918820090991411228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027628456416746422278) (lf 6272559594774731063308) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 123709890961569) (lf 7969885240535582031904) (lf 123709890961569) (lf 123709890961569)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 102263641554968) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 1026940568519524424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 720657306655916052) (lf 7449731143) (lf 7449731143)) (node (lf 136904835916005) (lf 7969885243834116915238) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 954865384912748602) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 8559955857719852957704) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217428) (lf 7305658333195195957270) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974903) (lf 1044953873154637912) (lf 974903) (lf 974903))) (node (node (lf 18143619768341) (lf 954848888546885656) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308721) (lf 7969786148149640167432) (lf 12819308721) (lf 12819308721)) (node (lf 6510321693) (lf 972878684917268506) (lf 6510321693) (lf 6510321693)) (lf 3211543)) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 7969669056758351577100) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876195) (lf 936839987327189028) (lf 1876195) (lf 1876195)) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 774704907143184412) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 8265123246295321624660) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 7453232284685629177876) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 8560081977201117233194) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 125353386082376) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 828747002958528520) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 1071957876451164182) (lf 14966907031) (lf 14966907031)) (node (lf 136904835801273) (lf 8560181070686570725444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590831888008332066826) (lf 112155286896664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 7305793433487435923464) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034767) (lf 936836688792289312) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 10625756950164884619280) (lf 8043618185729653817398) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 50032947060803) (lf 7969714092754625363980) (lf 50032947060803) (lf 50032947060803)) (node (lf 129757943210210) (lf 108863999754276) (lf 129757943210210) (lf 129757943210210)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 918836583665827898) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301387) (lf 891813890684928012) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143526599) (lf 1044957166320730148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 94562832187403) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 5460866824533992112136) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7674755343157132083220) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 7969903263730184568880) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 116557293158484) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 792708304429416456) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 8560262110191096102934) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8191327257303536304202) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 125351842578456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840311429) (lf 8560226073697495678984) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 1044936279357980704) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 9059893259) (lf 1409359877) (lf 1409359877)) (node (lf 7046832167) (lf 1008918473160097864) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132620) (lf 7453160227091591118868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755017) (lf 999900283486847014) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 918834388870463542) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 5903624711100845686792) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 7453205264187376533526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 909835988728627270) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1035953267681312868) (lf 14295474325) (lf 14295474325)) (node (lf 4094124061) (lf 7969741112153366380552) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867210) (lf 7305658335394219212826) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260685)) (node (node (lf 2214846487) (lf 1026906483658915868) (lf 2214846487) (lf 2214846487)) (node (lf 13893165251) (lf 7231790286609372577804) (lf 13893165251) (lf 13893165251)) (node (lf 141302345441441) (lf 8191264183819008819232) (lf 141302345441441) (lf 141302345441441)) (lf 3195211))) (node (node (node (lf 73735) (lf 112159514787864) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1026943867054456904) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 7453205263087864905748) (lf 14966989007) (lf 14966989007)) (node (lf 136355080093924) (lf 7969903258232626429990) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187857) (lf 102263910432826) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 675614713312362504) (lf 12349489300) (lf 12349489300)) (node (lf 14967054547) (lf 8191102048734865047574) (lf 14967054547) (lf 14967054547)) (node (lf 16712130743) (lf 7453376422963449479230) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233367) (lf 1116978477548142616) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416589985) (lf 891813890416492552) (lf 12416589985) (lf 12416589985)) (node (lf 15101305051) (lf 7305793443383040573466) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 12819095703) (lf 819749695013699628) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 6272586616372495335436) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007363) (lf 1071947978161569828) (lf 15504007363) (lf 15504007363)) (lf 3391835))) (node (node (node (lf 9195012228) (lf 918820095219302428) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577771) (lf 1008922872280514644) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 7453277320681902964756) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 8560262121186212380714) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 9329049672) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 7453178234893030866952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621060246) (lf 7453367393773962166294) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 892989) (lf 8560226106682844512324) (lf 892989) (lf 892989))) (node (node (lf 120407194837147) (lf 125351037042712) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 8191237149027105013768) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 828753601639006240) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711)) (node (node (lf 10805813393) (lf 981884780365283382) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221763) (lf 855760899175383052) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 909831583300042788) (lf 1892455) (lf 1892455)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1116992771199664182) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 7453232280287582666764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563847118798918) (lf 1044942872669356068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 129753983303820) (lf 9150621013826612281444) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553310987325458780586000) (lf 936849887495585812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941677) (lf 7453340386469849055280) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 1008918476045942860) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 6493974564656153624584) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 7453376400973216923670) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 7969903275824812474438) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 112157702848536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 7969885227341442498568) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 7969741125347505913888) (lf 15101321375) (lf 15101321375)) (lf 3244331))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 1035930175722291258) (lf 56628003266595) (lf 56628003266595)) (node (lf 112713566560397) (lf 7305793435686459179020) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394310) (lf 7305703377987562766374) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 981879286095626284) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 6124949611188743929864) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 8560289130689348747284) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 8781623053369664536624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 936823494652755976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909905995) (lf 828750302701420570) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 121506572230797) (lf 8264961085922410414108) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 8560289124092278980616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179345) (lf 8191210140623480274976) (lf 123710025179345) (lf 123710025179345)) (lf 3309887))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 4630618117) (lf 4630618117)) (node (lf 7046832137) (lf 981901273039798344) (lf 7046832137) (lf 7046832137)) (node (lf 5436465223) (lf 5903651739295679725588) (lf 5436465223) (lf 5436465223)) (node (lf 66527500738633) (lf 7305793449980110340134) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 1008906381418037302) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 7010429355525432049672) (lf 1499315) (lf 1499315)) (node (lf 119311307530437) (lf 101165136379926) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 936859785516154954) (lf 958565) (lf 958565))) (node (node (lf 30238650343447) (lf 1117019160485757030) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 7453250292487068925960) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 828759098794573850) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 6375596059) (lf 8265060165114212745244) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 8191020978444014092300) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005126304) (lf 8560289137286418513952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490125))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 125351842578504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 891794094777729044) (lf 14966972615) (lf 14966972615)) (node (lf 16040681643) (lf 8191291208715307974694) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731785) (lf 116557292929096) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 7305586267904576503816) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054487) (lf 7969786155846221561878) (lf 14967054487) (lf 14967054487)) (node (lf 13872496543863466164312) (lf 7969930293024530235454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573015638421454856) (lf 100060390408216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140750240546976) (lf 1044936277747367944) (lf 140750240546976) (lf 140750240546976)) (node (lf 15101305037) (lf 8560262112390119358490) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 53328528793625) (lf 1008900880974020652) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933703852041) (lf 7453178237092054122508) (lf 48933703852041) (lf 48933703852041)) (node (lf 55531981545509) (lf 855780690384781348) (lf 55531981545509) (lf 55531981545509)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3506547) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 954863184077553718) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 8560054939110678544396) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608643239) (lf 1044943972181000228) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 85771236016156) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 909801899371872264) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 7674728321559367811092) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 7674728336952530599984) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 1117004867103031372) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 7453205256490795139080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 8560181045397803286550) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640652350) (lf 8191291226307494019142) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286173) (lf 116555749425176) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 7674755336560062316552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 7453277327278972731424) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 8265096210403906191418) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 7969885229540465754124) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266164902) (lf 8560081975002093977638) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 94567329038380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 7305541231908302716936) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 7231817313704694988822) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 936853188446388286) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 1117012563684425818) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 1071931485487136776) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625001034) (lf 7969714100451206758426) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3383707)) (node (node (lf 720662262378037388) (lf 7822257242551085383708) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 43435608825923) (lf 5903624713299868942348) (lf 43435608825923) (lf 43435608825923)) (node (lf 123710025113761) (lf 8191237162221244547104) (lf 123710025113761) (lf 123710025113761)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 94567328481304) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 116555749425224) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 7305604288900155785236) (lf 6375989323) (lf 6375989323)) (node (lf 8121098345) (lf 8560172046994641551398) (lf 8121098345) (lf 8121098345))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 7674512142180183867400) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 972859988789985302) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 999913478834339920) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 819740897712504856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325103) (lf 7305703361494888349704) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 891813891624452122) (lf 6241869853) (lf 6241869853)) (lf 3195157)) (node (node (lf 10805829787) (lf 9150539909450900865052) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 7231799293808627335180) (lf 57729796874311) (lf 57729796874311)) (node (lf 6913040483) (lf 855775192826560548) (lf 6913040483) (lf 6913040483)) (lf 3375445))) (node (node (node (lf 1677860873) (lf 9060614168) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 136347495825480) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 6494001592850987663380) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723052202) (lf 8781695105466144456742) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436088337) (lf 119856096297032) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 8559964864919107715080) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 936849887629803542) (lf 14967005383) (lf 14967005383)) (node (lf 136905775325369) (lf 7674737355146901635140) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 981886979388424216) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 7674701293364533772296) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 101165807468576) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 87046200935750735069642768) (lf 1116987273641525292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99135754527523827993837576) (lf 6272613637970259607564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130307766132963) (lf 972874282441244708) (lf 130307766132963) (lf 130307766132963)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8412724203990356328502) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 7453277316283856453644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 999913472794427428) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 80999653353768227677749252) (lf 837764098019508268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 111063023394890) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 7969885233938512265236) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449927759) (lf 7453376415266868084784) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 8560009900915381501960) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 8781559988681230073878) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105569) (lf 8560289158177139441734) (lf 2105569) (lf 2105569))) (node (node (lf 18143888187405) (lf 119854284357656) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 8781559980984648679432) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 936849888300892192) (lf 53332689952801) (lf 53332689952801)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 8412724206189379584058) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898132676) (lf 8560262104693537964044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274597) (lf 909828290939273254) (lf 7047274597) (lf 7047274597))) (node (node (lf 647185) (lf 100064618414134) (lf 647185) (lf 647185)) (node (lf 7583703085) (lf 8559919828922833928200) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 936856486981271620) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 123154362925152) (lf 14295408787) (lf 14295408787)) (node (lf 102816283967642) (lf 7305658325498614562824) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733373595) (lf 909811792090529818) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 990879889489035404) (lf 954848888547246108) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 6493920523659648335884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 8191246169420499304480) (lf 123709890896033) (lf 123709890896033)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 102263909990424) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702001000833034) (lf 1035947767908483144) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449862223) (lf 6125039689778361270292) (lf 7449862223) (lf 7449862223)) (node (lf 136355080093924) (lf 8191246172719034187814) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695903) (lf 981886982677020730) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8781316786604770230280) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 7453232285785140805654) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 7305793463174249873470) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 981870486713761816) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819308705) (lf 8560081958509419560968) (lf 12819308705) (lf 12819308705)) (node (lf 6241820749) (lf 999900282681540634) (lf 6241820749) (lf 6241820749)) (lf 3227927)) (node (node (lf 10671579287) (lf 1026906484464451612) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 8559964867118130970636) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789635) (lf 972868784883023908) (lf 15369789635) (lf 15369789635)) (lf 3490133))) (node (node (node (lf 79174032212100) (lf 819740903416971292) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 8412697198885266473044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192783) (lf 7674593213570546450452) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194661) (lf 909828291207708714) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 125353654517832) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 7010456377123196321800) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716375) (lf 7453340372176197894166) (lf 16577716375) (lf 16577716375)) (node (lf 1153058410315186392) (lf 7674755369545411149892) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85232590957989897477251082) (lf 116553870278680) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 7453367386077380771848) (lf 13356277955) (lf 13356277955)) (node (lf 6510338139) (lf 972865486348124192) (lf 6510338139) (lf 6510338139)) (lf 3244321)) (node (node (lf 10805829789) (lf 8264979114614571089974) (lf 10805829789) (lf 10805829789)) (node (lf 12175202411205714526218) (lf 8560009903114404757516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127558718603460) (lf 111063023042596) (lf 127558718603460) (lf 127558718603460)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 954865381221662778) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 909828289194442764) (lf 130306155323595) (lf 130306155323595)) (node (lf 127008828350631) (lf 1071984262045827108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 94567328710700) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 5534653800828964536328) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8191264177221939052564) (lf 6107603027) (lf 6107603027)) (node (lf 131407076245678) (lf 8191264192615101841456) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 101164196855816) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 720660605190799386) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 8781623067663315697738) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663780156267462668) (lf 1117019159478976536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182341) (lf 8781587002582412951560) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738332016672) (lf 1071957877122252832) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 100064886702087) (lf 2483101701) (lf 2483101701)) (node (lf 7046750217) (lf 1026932871938015304) (lf 7046750217) (lf 7046750217)) (node (lf 8707854107422429315212) (lf 7674521155976508391444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121032807) (lf 1044936279760633894) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187979) (lf 954863185621057590) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 666607514057605128) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 7674566193072293806102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 936857586492899398) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 125353654616164) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 8191102041038283653128) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 7453232287984164061210) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 4228128799) (lf 1035913683047874588) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 7305577262904345001996) (lf 15503777987) (lf 15503777987)) (node (lf 141302345375905) (lf 8560199065293870940192) (lf 141302345375905) (lf 141302345375905)) (lf 3244363))) (node (node (node (lf 188423) (lf 116557292929048) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1035951066443415624) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 7969714097152671875092) (lf 16040730831) (lf 16040730831)) (node (lf 16644907238) (lf 8191264187117543702566) (lf 16644907238) (lf 16644907238))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 1140957193) (lf 1140957193)) (node (lf 1458324) (lf 6124994647185017716744) (lf 1458324) (lf 1458324)) (node (lf 14564352199) (lf 8560036930209727168534) (lf 14564352199) (lf 14564352199)) (node (lf 2023655) (lf 7674737351848366751806) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 94562832187416) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248493745) (lf 909828288926007304) (lf 17248493745) (lf 17248493745)) (node (lf 14832853205) (lf 7674728324857902694426) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 14966579351) (lf 837764093523214380) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 6493947545257412608012) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007331) (lf 792726996127137828) (lf 15504007331) (lf 15504007331)) (lf 3440987))) (node (node (node (lf 9664798854) (lf 954848891969896476) (lf 9664798854) (lf 9664798854)) (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 7674638249566820237332) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 891813893100847152) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 136348502523976) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 7969687068957837836296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004269683425430) (lf 7674728322658879438870) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 761917) (lf 8191327254005001420868) (lf 761917) (lf 761917))) (node (node (lf 102814874558611) (lf 126450682888216) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 8560172030501967134728) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 7231871362397781671968) (lf 15101321435) (lf 15101321435)) (lf 3309863)) (node (node (lf 123705863938193) (lf 1008906378532159542) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758980291) (lf 909804095509135372) (lf 13758980291) (lf 13758980291)) (node (lf 61029942616135) (lf 972881979022753828) (lf 61029942616135) (lf 61029942616135)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 7822338321638029361206) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 7674593209172499939340) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 936857579513495588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 129754184654988) (lf 1117018059967430756) (lf 129754184654988) (lf 129754184654988)) (node (lf 101553901350691461298487312) (lf 972878684514615316) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906676941) (lf 7969849220534656024624) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 1026932874555457612) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 828750301493461000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 7674737329858134196246) (lf 66526963769429) (lf 66526963769429)) (node (lf 17181802716) (lf 8191264204709729747014) (lf 17181802716) (lf 17181802716))) (node (node (lf 8043618172539944263818) (lf 981901273039798296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 8191246156226359771144) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 8560036935707285307424) (lf 14967070927) (lf 14967070927)) (lf 3260715))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 102262098165818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 7453367388276404027404) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394278) (lf 7453277330577507614758) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 1008900883591462956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 6493884492663606050824) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 693636808403271702) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488242360368) (lf 882809992917844030) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190509587) (lf 119855828041818) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584834533905444192282) (lf 972852292208590856) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909905947) (lf 7010483408616565243930) (lf 52232909905947) (lf 52232909905947)) (lf 3482023)) (node (node (lf 88521223348365) (lf 819740901605031964) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172895966150788) (lf 8781695088973470040072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490649) (lf 8560145022098342395936) (lf 141302345490649) (lf 141302345490649)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 9060614155) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667527847944) (lf 1008922871206674504) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6376005711) (lf 693635708891643924) (lf 6376005711) (lf 6376005711)) (node (lf 8121032805) (lf 7674728331454972461094) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 1026920779659116598) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 7231790284410349322248) (lf 1532083) (lf 1532083)) (node (lf 119311307530389) (lf 882787994900398102) (lf 119311307530389) (lf 119311307530389)) (node (lf 958549) (lf 972888582535184458) (lf 958549) (lf 958549))) (node (node (lf 84022336846697872777953286) (lf 1117019160754192486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 7969759126551875895304) (lf 4228341791) (lf 4228341791)) (node (lf 6510321755) (lf 7305703371390492999706) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 4228112407) (lf 9150503880653881835548) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 8559955859918876213260) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397715736690848) (lf 765703198936973348) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178833))) (node (node (node (lf 1368199) (lf 123154631229464) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1117018059967332424) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 909808493555646484) (lf 16040714439) (lf 16040714439)) (node (lf 15235375275) (lf 8560226090190170095654) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 116557561364552) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 7453160220494521352200) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667271) (lf 882806692101259286) (lf 16577667271) (lf 16577667271)) (node (lf 1693419988264583272) (lf 8191291221909447508030) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 100063074762776) (lf 1269787) (lf 1269787)) (node (lf 140750240481440) (lf 1071957875511640072) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101304989) (lf 747685501624156192) (lf 15101304989) (lf 15101304989)) (lf 3293467)) (node (node (lf 53328528777241) (lf 1026915279751938092) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874249) (lf 7969687071156861091852) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280644) (lf 891809487940616228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 9150539923744552026166) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 828759097855049740) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726957799) (lf 936859778536783908) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 936823497136144392) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 7969876226739257507860) (lf 123159329751244) (lf 123159329751244)) (node (lf 7584211047) (lf 7969876242132420296752) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 981901276059746388) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 7674566185375712411656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 7674755344256643710998) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640521278) (lf 8560226107782356140102) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236565) (lf 1117009263874179096) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 7969903241739952013320) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690051161) (lf 7969786161343779700768) (lf 53332690051161) (lf 53332690051161)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 954865383100809274) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 8560181039900245147660) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 7453115184498247565320) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 7453178242589612261398) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 972881985465417790) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 1026943869403299936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155454634) (lf 6494001586253917896712) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625000986) (lf 765696601867190298) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178761)) (node (node (lf 990879889489084564) (lf 8043618171436002656284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56629748359235) (lf 666609713080860684) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345490593) (lf 8560172043696106668064) (lf 141302345490593) (lf 141302345490593)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 100064618266648) (lf 13221568645) (lf 13221568645)) (node (lf 32438613270563) (lf 1117009263874179144) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 7453178241490100633620) (lf 7449731147) (lf 7449731147)) (node (lf 7584161865) (lf 7453376409769309945894) (lf 7584161865) (lf 7584161865))) (node (node (lf 1433735) (lf 102263910105146) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 7969660047360073564168) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 828753600967917590) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1044949475108126800) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 85766739034136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325087) (lf 7453277314084833198088) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 909828290133966874) (lf 6510321749) (lf 6510321749)) (lf 3227925)) (node (node (lf 10805829783) (lf 8412697168098940895260) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 7453160222693544607756) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778806339) (lf 891803990382395428) (lf 6778806339) (lf 6778806339)) (lf 3391829))) (node (node (node (lf 4899086345) (lf 136348502523928) (lf 4899086345) (lf 4899086345)) (node (lf 33538124898317) (lf 8265096220299510841420) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 828753600833699860) (lf 62127843434573) (lf 62127843434573)) (node (lf 129757540335786) (lf 828759099868315690) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5436219409) (lf 123154362794056) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 5903651732698609958920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161600663) (lf 972878684648833046) (lf 14161600663) (lf 14161600663)) (node (lf 141303956185305) (lf 7969885260326791331908) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738740763) (lf 1008908577555300376) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 7969849198544423469064) (lf 5033746499) (lf 5033746499)) (node (lf 8265136760400524181660) (lf 891800691847495712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522845)) (node (node (lf 10625756950164884652056) (lf 837769591081353270) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99135754527527676485861384) (lf 7305631306099873546252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307766132933) (lf 1044931877552914468) (lf 130307766132933) (lf 130307766132933)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1008906379606097974) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 8560081960708442816524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805324288167) (lf 1044949469739221028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000833945388945089052676) (lf 94562832187399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 114361558278224) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 8191246162823429537812) (lf 123159329751184) (lf 123159329751184)) (node (lf 13503521126143398363182) (lf 7674737344151785357360) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 1026937272601968724) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 747672307484622856) (lf 2039993) (lf 2039993)) (node (lf 66526426767385) (lf 7969930271034297679894) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 7969930299621600002122) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 123152819290136) (lf 33537319477261) (lf 33537319477261)) (node (lf 125908377247941) (lf 7969930263337716285448) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 972878685319921696) (lf 53332287299617) (lf 53332287299617)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 7046750245) (lf 954875276826345544) (lf 7046750245) (lf 7046750245)) (node (lf 8117504253868195217548) (lf 828744804740546580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 936849888703545382) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 100060390408203) (lf 385055) (lf 385055)) (node (lf 7583703057) (lf 5534689829625983565832) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 7231844335302459260950) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 999906881764573252) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 1117015861950873696) (lf 10537312389) (lf 10537312389)) (node (lf 855786745484361882) (lf 7453232278088559411208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 6272640667264605274138) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 1302559) (lf 981870486714122268) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 828743704692031500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 141302345441489) (lf 7674755349754201849888) (lf 141302345441489) (lf 141302345441489)) (lf 3457353))) (node (node (node (lf 882786900221427845) (lf 9060286488) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 119854284357704) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 6272613642368306118676) (lf 14027448523) (lf 14027448523)) (node (lf 136355080093924) (lf 8560181054193896308774) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 1695919) (lf 1695919)) (node (lf 12416606357) (lf 5682272789415183171592) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 7674593214670058078230) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 7674728344649111994430) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 1008892084880637976) (lf 48929945346069) (lf 48929945346069)) (node (lf 17248542905) (lf 855785093397463048) (lf 17248542905) (lf 17248542905)) (node (lf 6241820701) (lf 7453340374375221149722) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 693631310845132812) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 999890383049900068) (lf 15369789603) (lf 15369789603)) (lf 3539285))) (node (node (node (lf 79174032212100) (lf 837755301926486044) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 981901274516242516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395977) (lf 8191102047635353419796) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194637) (lf 972878685991010346) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 126452897726536) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 7231817306008113594376) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621060294) (lf 8191210135125922136086) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315186360) (lf 7969930296323065118788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897410068490) (lf 119852807815192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 7674728314962298044424) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 1044923081459793952) (lf 6510338127) (lf 6510338127)) (lf 3277089)) (node (node (lf 123705863954589) (lf 918834384642572342) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175256455500754599946) (lf 765688905285795852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757741859012) (lf 118759604551716) (lf 129757741859012) (lf 129757741859012)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 3691307043) (lf 981886979388538938) (lf 3691307043) (lf 3691307043)) (node (lf 114912724082829) (lf 936849886958714892) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 7010528451209908797478) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 918828891043889196) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 5682227753418909384712) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 8781559987581718446100) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913489) (lf 7969930285327948841008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 855758700152127496) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 6125039693076896153626) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 8781650089261079969866) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 774704902646890524) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964839618) (lf 8191327221019652587528) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944727638820388896) (lf 7453340377673756033056) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 1035940071326974024) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898083468) (lf 7969669061156398088212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642341) (lf 1071957877524906022) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 954863185889493046) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 6124985639985762959368) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974708232082422267924) (lf 7969714098252183502870) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 972886383511928902) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1117018061242564708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423171021246398492) (lf 8560036922513145774088) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 999920078253801626) (lf 6494019610548032061466) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 6375612447) (lf 85769423749148) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 7453151215494289850380) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191888) (lf 8781559994178788212768) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342667))) (node (node (node (lf 319495) (lf 116557561364504) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 123152819290184) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 8560009907512451268628) (lf 13893198023) (lf 13893198023)) (node (lf 16644907236) (lf 8560199068592405823526) (lf 16644907236) (lf 16644907236))) (node (node (lf 2214731789) (lf 112155286896647) (lf 2214731789) (lf 2214731789)) (node (lf 1507476) (lf 6493929528659879837704) (lf 1507476) (lf 1507476)) (node (lf 14564352151) (lf 7231916392896497319958) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 7674755366246876266558) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 954857684640038936) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248493729) (lf 936849886690279432) (lf 17248493729) (lf 17248493729)) (node (lf 14832853197) (lf 8560172040397571784730) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 14966841503) (lf 918828887084433452) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 828747003226963980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859779) (lf 855777391849848868) (lf 1859779) (lf 1859779)) (lf 3277151))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 1138699) (lf 1138699)) (node (lf 96768634470540) (lf 8412724223781565628506) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192777) (lf 7969786154746709934100) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 909828291610361904) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 954875280517398604) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 8559982879317617229832) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568620961942) (lf 7969876227838769135638) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1711431637323710524) (lf 8560262135479863541828) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120407060603027) (lf 7516782616) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 8781532959386884407304) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 7305658338692754096160) (lf 123710025195727) (lf 123710025195727)) (lf 3457321)) (node (node (lf 15100813469) (lf 1026920777310076982) (lf 15100813469) (lf 15100813469)) (node (lf 14698520779) (lf 936825693676011532) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 1044939574134423588) (lf 57731273252903) (lf 57731273252903)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p27854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e4573810b029d420611c8b44a0ff390483ece8520f708e45b55011a02241be69e906d95f608e46a45011a0de020c0e1906d0386020c14c90111ce2338418e820b021641e60bb9077a006095a808c2990472404280fc2990b16110481a50118386020c5a28ae7063a407c085901102ed41d62c5907389561502838c685050541be8378d3d05ce32ba837c083038641ac836ce271c423354602828f063a042c135817704aa400e8018764a0d70b9c670823915cd1e963f087a4a0d308e45ae50679c6a41961738cea8f7f1e9c3df475f903e1d7a831c10702a6051a830c08b03b23f2282fc0ff05420afa82ec1cf01b13e9e07d8fa69fc73f8c12b505b81de111c05d47458e8a02ea82cc04b1eb9415e02580631fb141560258f74a02f017c80b50538206116406c4fc9820601d622d80d8804b009400e807481333f2404c505182a2006c03b504f8b5213f2826c34512d1412e0428fb2a0931eac3974fc580b6021c7e2902ea08f101c2495005a00a07ca822c36f07ed410e3618f32a083040c3a147bb8f5a1ebe41087ba8e87023414f80d88e7f02ec39f8743103e203c39787af00e6001c1d9503f9e9206c281ec0670542036281ac1c3010640d281dc0c52073035c15f503781761d0c40787af0c020ee281ac10b05ce3eca819c257001e05c2818c039013140be221805b06de0f3c1da472180b600f4104872104ad1d263a480baa05b1e144078755204d40ae13382bea053133428f502780b605640a4502581a60afa80ec0c1018e4072803c159200d408e39f80baa04304ec26b4809904e2024359501f863a0d2a80ec42b0151406e2ca8488a033016c0ac814c8f471fe43d1477181761dc40f9501782160704042831d05ce05c480687639f721d8a7d6c01501763eb438c50158fc21e22809c1111f491ed63d387b4a0231e943f087669f933f2405d500f8e8202ea806c10b028d094618e8250a01702141284ff58d863fd2804c8350f33209c3cc500780b603940dd81eb028e40167dc8774a0071fe43c35001809a01da7f8c0631fe13ffe1298ffd812a1f2e3c487e10e791c9639287ca8e431e2400a87e10e413fee15082289ff31bfc409882710491dfe401877e9f433e840f84ff7818203347de46e98d86127428785490dd11ca639487d49feb1b2c37347db904e1f6a7f9cfb90f09205640b88148e8f1d1c05d47cf904e1f3a7f8c0fb1f793fbe28c84d29fdb07fc1b34feb83ae0d427f4c6331e753f9e161834506453f9622e80d89f8f11a42c540f181e23f1a7cfc0c1018e3e7a7d2c06503b63e927f1c0bb1f5a1e0a3c0c81f0f013f8632f86269fbf169427e4fdd841618041134779901e1de2398c80f0e613f6e02e81489fb303c403a4fb380ba3eca3cbc8330f2d3f5e06a83509fab01347ae473790421cda79ec6b30dfe3cf44034fd390621c3a7e8c6c31f1e20c637f8f3d10613f3e41087829f9b07fc1b44fcb8372064405d80971f931cfc40f87349f8f022402580a69f8b1ed4392c0bb0e4a1d227e1c74301753f0640787ae9f7f0dbc1dc4fbd809a01d27ddc08f08ae03627dbcfb701753ed67da80ba9f73203c3aa4fb78eaa203c3a14fb58e8a3dac0a34fb381761d0c38ec71d0eaa053a3a8c81f0ea13eae02e8faa9f631fe43b24faf90421d823d5c81f0f553eb641087409f4302ec3b8cfa10ee1061e04581869f57042c7d4c0bb0e861c743aa81488ef704440a847578eae1fe43bd477d83d604b609687730e9b20843a647238e461df27d3c04b00e93e9617c81509f4703d415f418b811604640c54fa1903e1cfa7cfc051014d2006061835080f7018c03d47278e4e20027cec6cb0e1a3cbc3724f9b809e3d1a7ccc08b03153cce3658f328f2b15a4268472b8e561e527cbc51b0df13e5610982150d8102762b6809c8dd312f43ea86e90e531ca440d4f938aa6079c2cd4f918d9a18ec372419982da0662396c8110e5a20c47c7c6cb0e1d3e36251851b1f0d3e2e369870e9f13128c2b58f878276134a3c8c8330f213e1636186e89f07157c383480b90161aca3b5c76b0fa3205c3e8475d8e521d723ecc8330fb13e060ff85c8813b07ec04e81b09eff0aa41324f7d8ad21a1c1cb84349ef71a0c2af83ff0869126640a88170fd1123e24780c509313de600d803107413dde27984ed02453dd603180fb00e916f61bc85bc9ee73dcc5cb83cd17093dce7b78b9b07a22e0a7b8c0c501aa080a7b7c3e307962e2203bc0f900ed3db63d88f6b8ff21d5a30ac3c10c17182c30a86c09ed30b1c16c4f678196034401a44f98dba13e4034845f07813d96379851e9ec711a406c4f618aca10ea7afc6b50d7613ea7aec0f91ead3d6e34587069eb316b422d84969eaf018c03c4f55854a1a722dec08f08be101227fc4ff0d6e13e22dac5bd0b6a1c1a7a9c5ab0b461c1a7a8c45b092e03042c54f4f89f613e436e8f4c9e8b023c1bb8f449e9b11647a5c06906ea0f027a4c1d30b5a116c2c54f4780c603f403b4f458832115c2024f438d7e0b627a0c6cf0a2a1ba279fc56d0e0d3cf641988229e771b0c37385e910261fbe41387ee8f1b1bfc3c6880310553ce63458f378aca1c1a79ac5470a5d3cce3738f318e1a3cbe4088f2d906620c2795c12103093ca636186510a221baa793c6c30d9e1ba2792c4a7095200d2208c6770aa21042372c6c30dc9) (q (ReplayFast.packedGroup 6 0xeda0bac08302e9089e02f8226829f01740a7414b80ba052a0a6c05d0299051e02e8146812f020404b441188f6104225fc6c7097d130e36384c289831b1c26044bd8d8e12f212bc08504ad0fde04383f68dcf1b0c37346eb8d861baa25dc6c70975095604282548bd71b142f545e78d8a179a2f4c6c50bd11fde0328fbc8fe7205c4054793902e1e4a3f8c8170fe11fb641388228f83209c3e0478b904e1e2a38dc80f0e351d3e407874e8f53207c8114717903e1c5a3cfc7a90f3d1dbe3d4876e8fd71fb43f547d58fda1f523e2c7ed0f891ee63f687b88edb1fb43b647e390061fda3e1c8030f851ede40187b68fc3200c3f9471f90661c7a3d3c7a70fc50cfe3f0833e8ff31f843fd47df8ff21f7a3bbc7f90eed1c6641087188dff20bc37f4825905a1bfa411c8250dfd203641186fe900f20ac37f47a190521bfa359c80d0d651c7e40386b2867f1e8419f40158e3e005238dc71b00291c6638c80148e2f1c5c00a4f59863a070c14a834a9e57019c7fd4e9d8ad63e3274ac6d91f2d33860468f7e98f704047ac4405811e1012057c089015d02ae04480aa8453019c114423180ce08c2116c067045908ae033822a845f019c1174265811a09921e0c06907810546032815080fb018c03e40a9811202a2053c089014d02b604480ac8f13022c7954185811606120c1c08b0305062604581888293013c7ae40bb829202ec7208e851aae39e41468083041631ec6cf80eb19c2308c135819104a61e243f0873d012a00dc01c807b16d533867428fd920f531ee73c820b1aae020c742828d0e82322463d8c2301c209ac02081931ffd31ee03b907c8ef71a1c383407780ca01da05dc1491fee02ec3bd8d49169e389c7388c150106070c14c831d0416037412b87890fc21d9c81690791b1a0644819826d1bd11dee3bd8c7b19c242041058239051e2c3483b8aae99c3020c1478e21166e3604602831d01ce064401c826b19c11dee837877b18f7421c69e477b8e82073c147806503860c743bd8151051e082c082903104721e0e5658193155d1dee0428c0518e609ac084819304aa400c0b84741839e07ce032877a81773fdc0a481f31a922d3c7138e710106070c18e805b0532082c12b87830f1220843f087410ee61d9c8428d8d01ca02ec8448c7b02220394041806502a207747cf8e9d031a11440ba8e950ae613a40f681631d3542260418109031e05c2842c065039e054400d81050ec907ce7fb81f320df4204710505b8bbe00d280ec42b092507ce7fb8149210a07cc80e90869f3f030402880891f3e41bc054501d8416017c042828f00ca0c7412b87830f1220843f087410ece422c844811102a208e40ee80c1022201440e1828f01122c345c880eb20b602ec5c684510af22e040ba84e909de063409f80a9203a1e52845c28f04160424818818f04722c32844c239159507ce042828f00ca2cdc69e8d8101ce070c18e908918e604440a881dd1cba07cc4108783210507ce02d87410ee602ec22885771c9e07cc27481631cb542260af818f0ec207aa842cff70292421410581cf051e01940a8801b020a1d94843c23915f51d960798089206206343b250859fee41fe59b823f1ba13ff607980890ecb02a4053876504053cde38a8f369fef05240328ffd1a92389c738808303860c7414c820b04ae1e243f087671fb2305481690791b1a064481881091fee31ea83cc065039e0542816c083020a04440b8819318f53ff60a4902d1ffa40327fbcff702a141be34582809ffb3ff47ec906f200141de070826b032240ca837c28f041641b4032823302a23fdc82890310212319a836c105022240c4828d0510322063c5df505197e2064c62d5033810a0c7412b87890fc21cf48188003012940c604281c3063a41dc0b8502d851e388469e808503860c747fe8d8101d63f64602826b032209543c487e10e7a1d9c8164761810a1ddc3b987f910421e1c3b090329fb3012c0328fd89ffb01940e7905099c33ff412a47658e2a3ce20a4c1490eca390474282331bf501de02580768ecb1d946a48e271ce233843c7c08303860c74085805f0532082c17390848ecb415c3b2878f201b08cc6f0478f8f1e4032816c095000605c2806c23319911e3e3c79001846634d23c7c2e7038e082c042805f051e0c748434765851e018c7108d3d19aa301404281c3063a042c13582550f121f843b381710322064c6c0900118e51d560e1805f05ce40320a4c14920fd0ae6041907882930ae43c78e271c422cdc69e8cd5010a0c740e1810b0eca05dc0b881491b0240b4042828f20d905260c6805b010a0a3c07990830f0a203c3aa906f1cba40c40a4506f8f0620843a0906ea10702148364765863a021414787650ff21e1c836c25720d708246e8503182ba11bc72d50118af23eca3c7d06b210641b238ec5bb0e0d11be0e985a904050ae683f90110a421c748358e271c422cdc69e8c05051e021418e805b01ce070c01c826b04aa1e0c3c488210fc21d043c7873d017640c404a81911b0241bc72e828f057211bc7a48e58a0df039c02d828f0af202ea38ed06f20fe020c0e190831c4e388459b8cd5180a0a3c18e805b021609ac38e8254a107070c041805f0532420c7388ce1063a082c843c10b210b095c38ec71d0f09420e14c805f0386020c840831d0416095c3c2880f0eaa) (ReplayFast.packedGroup 6 0x3ec4807880d1ffa05d280bc2931fba37ec1498fdd04163f2c80b8cc90fee319a834c0910526082c0c89051161a367c18e82570f0a3ee43aa87f7197540c6149820b0f0640c45b5831d1f96422c12b503185263f748188dfaa0cf0a9415f503184163f2c7ea8c668f070244149820b032615cc5b587831f2f0c7412b90690f0d15ce2b98fd5191115ce149820b063a095c3c387a306b61c8464143ad82d60a4c105808500be02ec1d690671cc23e5c5b58aaf161a0c7480b80890ec2095c57381ed0f0e3f3c0328fb1201e05d422085731722077427980d917020a942298b949f2f05ac1058f972061419e1d6816b0526082c05d906716d60c7441582570212422e3c38acb20d31e8c3905067875a05ac10590592063308c415901702122f3c3fb8bbe9cbf3aac105882b0212320a1d6c0bb02d60a4c105808500be0eb48188e611cbe2dac557831d01121e0412b827d0f0a3f3c7dc900f0eaa1104573806520bb03640ee8b9108aa40d67428b949cbf0a4c10590551cbe308a818c3ad02d60a4c105808500be40c45b58aaf063a070c04482570f0a3f3c7dc900f0eaa1104573806520b940c60b582930416021402f806320b2308c18e81c304ae1e147e78fb9201e1d542208bcf039e03641998854875b063405d82a5075a40d455790310f0140d681a8fd920a140d6152818d01e240c613e866c9cc3070c0dc8d9e9cbf414418e87f704ae2f3c3c28e599f721d523c0c18d01e2029c5868051031e2b2a1d6c0bb05760d6c60e80f116b905ae05d83ad20d22cdc0b58c0501ba38847208295206a34f40b58c05017606448188d808e430d6c7ac82e10e82419a0b5c0bb02d60eb61a98e3482d705ac7108d3d1c821e0469e8e21210e3604720829502d641a459b80e5063a06e43b081ed0ebe1cbc05d80f5010601cc6e8858d00b6082412b8fcf201e110423884971cb10dae1ac8e4082d702ec71a8353017603d40c68d3d210e36040c78c7300a2029c13e8267015241a459b80e5037237441218e5f007a3884104808900b6020c7208333052a0c7412887851f9e1cc48078073088239841b58105021605ac66a806501b204fc4b681dd0ad214fa1b5c4411c421c841b583ad1c9e0f04308866c9cc311041528e610892115472c8e5d1ea6125a843d0310175420e2b487068f03000c002882a8ebf0c7414a875f0f0242040078256a1030c740e18170a0d334f405d8f972062360471a8c0501be0644710906906a63902834c295206b3f746e8503186b638d27cbd05501753e361a780d89ec70a8c0ef8fc89c4f077c7134f1d827e045416c4e858d3a39fe2ec866e982b1a1414240bb8176305473f4e7183da025c3b9c7370ee5305605d8c151ce9389e1588f629bd3174c3374d8d8bb218aa6a4c74d025d305605d8d4f1d0a082c1468c1504d602ec818819121063e5c01b807b16b9305605d8c1d1d0a02ec82b9068969f3c7422a8f1a817702ec5a78f8d1c4e35247388c1505260d546c6819101be37a47eec26d1fb940367dc8fda9f2f00e406e8f969f1b2d3c05d8e851f1a4034843828d1a862f941059035009a313a81ac0eb032a0104840500d847240d48065085881e025a81ad035210a03ac146908b155e09ac0c88fdd1645422e01b807aa10b082c1469083155e42145e78fa52113006c03d5085851a082c8418153177e0136026807aa06b0a34105823301d62ff41358191206a094a841c0eb032242061358f969f1b02ec7c683551a553e36742903120193a1669e8e851c412d3e82b8f8d169e389a83fcf6b002941be379865e9f1b415c7c6906e835703dc0d5842d015141f63cb880ca0f717ec32e507786ea0e82829c03307453e367c69052a0c73f6c3a8874aa0a73a1469e504585621a72096c12d03d91d8e7ed876302e540d60dc878720671ddc0f550319d0a02ec1198f8d1ae208e4119820b20623f54591503185160d5460e8c8304d603840c980411f2d40b61638334a00705c48018256a04f11146d8502386da0ed280dc42f015540460ed81f29e77173479d50018d061c1a7ffc6871e7d3a167428d8120fe03ac1459057180a09ac0c88fdd1ba13ff63ec85730a593fee1ba83a49fef11c40f64fdd808608247cbc0950f96094a742c28b1d0a301413580e120fe3f5463981930082025439a878120d6094a7bfc6771e793a1682c907e817702ec1708f7f1f2e3a146a48e711ee70a5418e81c304163dcc12b4fd9809a3d5a7e5c19306193e5e7bf8f9720193f163e288249f2f3dfc7cb80bb05c24004105828d1f8a1e1c3d182331eb237ea7e2c25704a60c741358c229f2f3dfc82b8f97169f2d3c11a8de89f7f042c0a74fbd8de619727cfc051034e3ff27cbcf7f1f1b415c119823916450c36084882a860f0c1c35c830c9eff34f472081c31c420a5418e80bb05c2420c7b9c7870f460d2a7b7c1cb202120ce14a90328133020404c482f81be3f2a30ac0690c291c860428720905b112c7e244f989f213ea415c2952061094604282509053111c80d4827810e4112411c299206920860308fdc903f11347df48178c623dca407c1bb20c501e60348078901701a482948038376409a3fdc3e51edd01ce02d807282e3020c0b84253810a094a0b9c08302e505de0418176876b01841da4095810202521fac08707e90ece03083b2877301841dc43b780c2))) (q (q (ReplayFast.packedGroup 6 0x20ac0b58d9f02c63b82415ca8d02c63c5c2228f048d2b3984149820b00be02143c1831d02d620ac34a810b02b20b9c15c8f6f1b7520ae10587831cc2017c0b5882b08db058c0ac8d111a1e1114236482b9b6e32ec222815d1b6213846dc47839b3e056467a446d89c234120bac2930416017c0ba43ad9b6e111c6dd417597e20eb41a98e6110561e0c18e816b0eca095c06981dd0f0e3ec459184410206398464e846d0af205d474286850d060634056905097e3320c0af8d928f070eb4730882b063a05ac3b281dd0f062c8e084815f057215e46dd47838f06326a415cc8902be367a3b2c065063a05ac12b84410f0e1e8c7ac82e102a200a400d810520da20ac07a818d01b20aec05343ad875a32ec0af8c3a875b05540ac8c5a839f02ec1d680bb01e2073c149820b06b20d6c7cb8eaa88db322464f8c9d038611540b541cf86b20d6c1058eab08da0d6c755820b05260c7412b87870f46070c1a582e120ca320c0e781510212006c3b24783888e32723afc2351bf51a5668784471a250dae078820b01761fdc1b58afb161a0c345ae8afb166e1d7c1498b230372082c02f831d02d61e3c12b8ae70f0a1de434a8782972b15ac383469584160a4c088869500ca110408180890ae6417234ac0d3054a05445ca82e10d2a089a3afcb5d171a1d7c59bc35316d52c8e0288783955e302c591475f8372082c02f816b088e11145c88b810f1e13cc573472185ce3d62186c7210ebe0c321b5c0f1052602ec1b58ff117e10dae07d8fd90526082c59b80631f4e41441b583530f05302e0c88fdc97e334ac6278d3520aa2f940ca8fdc966f415c8288b36968b042c1738f6f05711fde05d80f10526082c3fb8fd515f60d647cb8b6a966f32bc60e47f781760d6c5ae80bb06b6353c05d80f106b6415c1ac8c788f073324611436b9056319c0848fdd177d03c603b8d3d01e22cdc02d90871b0203940af816302b238d46398e5b19aa404c2728e411cba0dac22884e91c9d1e061be837b0d810dae6c081b920d605aa078c0bb1fe203c20b5c085052a0c747f140f1817601dc6e8820901f634f4639810901e236040a9818f1c6a33544158ffd1c8103c605d8dd118e634f41049059180a3f2c1b5407782d601dc078810f98162d12078c0f1021d1d861a98d9280ef043c03b80e502d61d8411a8d708ec301dc0b580bb046a409a3aac459078101de087807715f603c606d807c80ef043c05d80f100ed15ce13e901a81e303c41a98359035507be0f780df01da30c20f7cbf101c636da0d5cc1d01be364a078d0570ebd01de08780bb00ee06ac0788ff1155e037c58640f1835603c403b816b021e02d405880b301764154586820b16d60c7412b87870f461e147e0882b00221d843aa81111eb20b84111815103ba2e441dc8b8109d22e3c2c981ee835701dc05d835b1faa2d72078c077024a05ac08780db017615cc83480f11fe22aba078c0bb02d6043c03b81250ae606ac5ae80b301b604942b99069031a1fdc07841ab81b61e0413e80511fe22c340768b8d035640aa2b9c57306b62d7203bc16b0416043c05980bb00ee0c343c190551a87350c084882b1846037c6cf4d4398b6037c5df478382d602ec08780b300ee1e0c72f4c799d56082c236478386b602ea186cb6b061a2b2a03bc07720a241543904077831a1e0c1ad80f1183a01dc5ae40f1841603c43aac20b16d62b9c18e87551fe6095a078cc1d01e2099c12987851d56396467547219596063c586410f821e05ac3908c0b846a3782390c10f01761c841a98e748efb0b1416c47218176043c5a28e791cea350c82a8c0b1fe231e40c980410212070c1ad877d1b11043e0b580bb021e37d43904e0f80e640cc3994df5846a0d4c6fa4721821e1c840b58bfd846a34d2390c10f02d602ec39080f501fe040c5fe8c231b3e06441498cc99fba37ea5fece610526082c042805f063a095c3c287871f9e1cc47d88777201e08d45fe9081000601cc6b88ff71c1d1c86087816b046a1c840e18dfa8e43043c0b582351bf602ec0b5810f046a3324149820b010a017c18e82570f0a1e1c7e787311f621ddc8078721211a2ff65fe81911ae11c860b5829304160c7412b87870f4602ec087823519921c841ad846d88da3072633cbfd1f96319a664cdfb0526082c042805f063a095c3c287871f9e1cc47dc8fb10eee403c3aa8cc9204e40c4846d081000601cc2208d7103da163423884971c1d422e0ee8150a06306346fa8d71031e319c0888051014e02a409f827d0ad240ae1ae8706a04f0d6c6fa50178d0619ba236cfcb1905043e0b580bb021e11b41a98d4e88db11b43afc35316b911b63af846ca00740ac1294ffd9f4a355e00d8f568ebf0d6414983530ebe32be7ee8df4951b409c6db48338ba617c23afc1911b2511b682b83531839043e0b582930416021402f80bb021e03ec07a80ff02062bec5b58b0d155e39845c6831d03221d8480182570ebe07b40018fcf0e6a403c2368096821f05ac14980bb021e355c57d83ad1a5641545f28a8d195e20cc0ca87f7189d2a36173905517ca0eb469581bd1a6a0a4c105826d04a61e147dc814c90673f7469a43ad86b6353a087c16b0526082c042805f01760eb48188e6120d2405c5468b6b161a0c7441588330ebe1d8412b8003021e09bc138873503da1e1c7e780970aa2) (ReplayFast.packedGroup 6 0x22c19a4eab871a0e1c4794e8f881610245dd4e798d4a39d639388188b8317041d94e61978605745d44e5f8ce21a0c2024e5d8d06124a72dc2391761396603484fe9c9f04040798bc09c830f3c1db47cb84d602543e5900a9c6b1cec04b4e218fd62092154c08d055203626fdc5bd1beb1a0c3354de9855a08a26f0c11f1f31374602e8fa8813f0af4345809f0505009606b80c5004a08aa69ac45f1a69310661f8c4109c230e26dfc1bb1f6e05326ddc519074136e613e80f5015536de1a28f271e5e1c3a6d8c56d014a06d26cfc2a306a1364e2348f549b133cb438545e98b9a17a26c0c5630e0d35c62b187f69ab3158c2684d4f895614f26a1c7130e0d34f62e985f69a6b0de41e04d2b862e1be636c86f89a2b1a243834d138d0a1c1a1d4c4230e0d0e7e1cf801f0751344640387270d51341607b80aa99ef014c2128377074133d635e85f699d71f544124cd58aba12942694cc987fe05d265dc7cf0fde179c35784ba9967128c7f74caf858e0b7264fc39709ad3276370850089ab128c26a4c898ac6320e25184d298f30e5c2fb4c7384be0cd2633c63f0dcd316e3e8879a989f174c3344c3b8e2a07fc1b24c3186820cc2605c55f07fe14ea5fec56116d52fc63b6882497231f9c2cc4b6b830214f25aec5d700692d3e3ea881b1f092d1624e8b378fba2c8e3e884bc8fd31f9c3f487cf161b205425e86ad1f0904e609c84d695f7175c2ea803495cf141c25e84bb024a0e0c0da843f03c611ac2cf47f3894a14ea0fec5490fe507de0fe81f701b12abe40a8f26953304ec16e4a958d021c1a546c6730e0d28c612f866a90573fe4372482984be2086163832e8fff20547c247f78e2a1c1a3f9c49d0a611e3e154832b1fd502762b6809d01b202240d847738abe15020f5c1eb0ee602523c4c05301511e1e3c481c10f0d1e263c48cab039235623c4c1c70386072c6594787838a070c67b478383a6040403a476580ba207c7b6814e8ec3010402e80df0ec2203c3a887348ec3065404a434b851e0d2a3afc5d90cd11cf614787470f4a0d2a30fc5670369171e01f83c9076a170682480728b0f15cc74c83df1d1515ce1e483d31d1d11b62ad8565030a006c054436b8b0e12ac29d431f83aa04640c1431b8d1610f2186c5370f110c062e387030b810ae608f82c7030507be0ea8150839f071c173814682eb12ac2ad857d0a7505ae08981cd033e060a078c6811bd102ee0c18187024214ea025c0bb009603c4710410f857e035c24940f1821e01de07d807c809701dc0b5806d02d602ec3fb804b15f634ac03180df1f4e2f92025c7f702d603c405d81750096073c5ae816b01b63f620e7c0db0526082c7f88b0d01be2abc0288573039e2b9c809811116d60c7412b87870f463d64170815101a603540ee8b910e1240d20e7cff10f1e2cda0d5c5b70e0d012e105830d039e036c7ab804b0355073e0318fa720a20d4c6a141758fee05ac05d81ef02ea41540768b8c82eb2c3482a81ee82d703c41b58bfd039e0dac07882930416017c0428077017605d4180810302d60a8c15c846d20263b246c987ff09d206fc75d84510c3d0ae641081df06361d820b5c0bb00ee03c41b581cf060205d4149820b00be021473082b9063e034c06a81e10ebe058c0b58ee11dc61d943a3901504a6099c08182be82d70c040ba831f01a603540f0875f02c63984105805f063a05ac39e84e90f061fcc22a84511e111fce78384531e3d1e0e08180d501a63a1434282be8e7b3c6c3ff8b4f08a23c1427785430e791d7e730820b00be367c6dd831d02d611446c98db109de150c2748dbb08aa36fc39ec35d066615dc2bc8e8514621c142e1431f9cc2082c02f873d02220544170831f02c61e0c0b5875e8f073dcc7708ee30ecb13a42288eda8e7b398408182930416017c3c1831d02d6095c22090150e7a1d940ac8d1308aa114468a8d05054a202c0448493179e101c01c8191012d1d9618e82930416021465d8b451b750ae60e78e61017601dc078836b0602040c22d82b903ba1e0c3f9816302b2344434ac5a5092d0eb62f0905a85733984149820b00be0ae4272831f02c61d94770431f9cc20a4c105805f0eca367a15cce610f060ae418dc16302b234442d2845b0206162c83a855f09290ae61058293063a32ec085815d057236e429085a5203d0c061d6830103b611b2180c3ad02ea0a4c105805f010a1a542368111202605447648d931d8a2a543ff8301060a137c0df84470b2a13a436087471f861ea43a28ebb0b9640547e087c70fbe0f3c1db86030766095c2bd8829090a0dc418f831b0a463dfa34ac3ad02ea1a54410d01309ca1ffe6c981631d8d1a561d6846d8ec205641a98cea875b05d4149820b00be0214730869501a6030423681dd075a3b7c77184470c3f1d1c80a9002875b082c02f816b075a058c30f84e90ffe111c2288f028fff3c642228f068c3f3c5c2238f1a88db05d434a8e610416017c3c181e102d611b43f9461b8c36187c36047f384160a4c18e82570f0a3ee465d810b05ce053a34ace610526082c02f808505661a54088815105c21b844158f731dbe367c54c8ee302c6111c2ca8eab1dc21d1c3d4874505ea137c2748723202a1f1c3ef86c11db6089c12b857b0b960f3c41086030bfe0c7c29387f3091212143ff86770d4920ae73084e509e6)) (q (ReplayFast.packedGroup 6 0x1b3c61188a90e2a2a3469788a315e222942a68c57115934be19d85571a4f3ea40b686c3169d344e047808b093612742a088a499870e9421e4c23819602f404780890b1a154c611867311563dfc45047e990e60cec36786c30a8a1fa44518af10ad22294450816d11562d3e37f879f1fcd22ae047808d11551fa643987e90a1e21323f4c545169e2134047808b025212f424d849d114a3ea42a181e70ae21fa42cd4cb391261b3c4688bed1152228c2a785071f0a204c40d87cf0fd632ac0f1859b109a15c4659854f011e022404581b30a7e049469088a4996732ac38281a91b9932ae044808b036206b42b08125194e2292455c67b01e222aa611c6c30fda204c7a0884c980b172c3374bf981120234344828497ef215444a8b238112023460a4b1f8e2a158c68948718e0a0a0a42ac31704fe3c7c064802b10e222c41148b1f11a2235c5918bed102621544694bed8112022c5eec56b179f04ec0d948d18112022c69348558f9e1b3c047808901162c8c2a7850710361fac42a8bdd11aa127437484bb024a06b40d981e306aa15b42cf88d10812103c6118bcf05ce30125eec5611ed92c7e46c86c310ee0cf458f88d70aa63fe4591cf29119d2366047808d0cfa03c446c4b1f90ee1b3c0478bdd16462c7c0ba88d4963f2c7c6e64bdd8e2a1b3c578856311aa1c1c58fc54d067a19cc62b88da9633158c6594ad798a606445d7487190e22326047808d01e121c643888c9011a023c382866c91932f744388f1f062e09fc58f86c30d1a2fe47998267005600640648229017a023404583411632086c44388c91eae2fb4491816d15ae34da5f6c0c7017a15742ad8b2304062fb258cc0c9005608a405e8019011a022c6978cc310ea419c5fb8f5d1631304636183451e652fe601580c90452031c1a88bf90c8e2fee1a288c897f302346ef82371c3d2f760648267017a0afc43887030192031c625808906aa2fe45ee4b19819200ac114808d1b8e377411c8b1897f30c745fd826d04d23042438cf1f062e09fc58f8cab04ce032405e82bf1eda2fe4367887110e92fe6047808d01e2032c0648bf91a661a0c7e54d3390f605b44804bf98cfe3e9c5fc8922995734fc6998bdd97ba32aa69fc0c904ce02f4044808d01162f6c6978273057e34fa5eec089011609b41348bdc97f72fec1358de498af1b0c7db4c4b86a20d9a5f6c08d18962fb40c8819318ad2fb66258089011a2ecc0c78bec97ef02240468bf7032235a25fcc0891f4e22044948093056a086c5fc4fa786721b0c2a58fa7111a3ede7fc8d309f4f0224046808b02da024c6558bdd04d22f6a699c2671e3534c632686e6963f02240458b1f1a4f159c0ff81b0963f02f400c8f57019200ac11483390196031c01080890116349c42d856d013a06cc1ad835506be049409d87070ce61a1c6988b0d118a2c7c4984d31819200ac11488bf122e2c7e10d8b1e961b153c5864d27867219fc6938d310e0a15ac2b0885f1a663736047808d1f4d34ce0928b0d10ce231449086cf0dd134c6693867f06721b0c044808b0366049409d885f161a219c462850f155f2abc3d04b0d8d86141c41287a10faa2c3242fc6c310be22fc48a8ff91e81349e044808b0a8a15542a881b30276245242dc3390d860224045885b117624147a088151a461e842a2854f036604ec47f4d23811e023433e8fb6963f02346558cc3063a373458f82391bc9330e6ef8cc305ce371a690c509194f127425e4af1811e022c2ae8ca690e305b4460427f9e3e031c05e88dd15e209fc448816d125a34842ad855d1272247c5918871040604a428481e70a3e3172690c8dd1e3e2bc413f889102da3db44964b238052006409f427f84fe22bc59187050a8a15ac2b685610ace247c486892d12721b1c24e8d211a460494438850905ba12ec35e8383071a17dc49f4d23893a12f428488709a4319fc19c8cea964709fc45783390112022c0d881b306be07fc0928871127204ec383891f0ce61b1c2a785091eda2c8c4964cab811202340458bd71a5e09ac6984ca7894a150213fc089011a022c13f828506b62bd638281b095e3348457a80bd01120064046808b10e23d5c6558bd71a66329c6978af104d60d4c1aa81591a4532ae047808d043603c449f4af5919a22bc1a28af495af0b9c56b8235194d2bd605e808900320234045887120e20d4c1ad8cab1eae349c0ac8af48c1318243604a9382da352a192c08d01160c94549907c9a430d144664c4b811202340458bdb1a4206546254fd1868a23027e5ce850cd920c6418870c9f6f03c44834fa9811e22940ba88a89f4f19bc7cbc6bd05b9207636782ef1f0a1cae395881c9f0f05b483e83229eb3023c046867d1eb13dfe24b843a9ee715c41a28fd09edf15d42974f6d811e022c8394f5981e22322797c9110a0e2482757c8bf0a0e231273bc08d0116354c73b831d1d5d3c7e01480c702a13c6e06480bd057d2c8e24e8b230f413c5e67584ba90571b0c4154bf383262fca784c2a7042208aa10cc0530155085e10b82190d813c1e3f3859a9e0b021414587468e2f017c10387169e0718041db4c238812103c6114ee38da21c32770c0ff1dbf074406c43a98aca0ea276dc0ff03a60362764c45909253b1e25684f106fa1b0272cc0651cb12dae2558b6a9d8b159c28c8ebb89463e1a154c2a901b2) (ReplayFast.packedGroup 6 0x219c2f941fd84fe008409589391296243448f808f005a0064046847b01e224fc1d3838d1d6906761c5807116b1066e10d85ea82571c4c13f80c9018e02f41a882bf06c5049e06580bd092d01fe010827f119a01fc093812b118105a635f82da82571c4c13f80c9018e02f47b6856106a2080c1b241278112022c093887517ba049c43a8893117e231406580bd005a006442888b9025615b445d8491074211dc1c38eb482571b1c2a38f590672022404581b3024a33ac6904127918a1c4c06380bd00520064045818d02da3a5445f8851040604fc0f38129188901fe01088cd0e2609fc025c51d0df1008613f8f1f011e1fa401086b3009621d4462816900fe05d4460407f917e155c7ac883d06721b0c044807f011a022c0b686ff101a1dbc3ec81fd049a22ec04983f317b62f2c0ce819b049e04ac093907f101d09362b287d482d31c545788563118205b4044808b17be024c80088ba80973c7c13f87e900421acc0258af102d209341388d71124109c636180c901120234015808b0a9a05b416183391a822f7c65482710dfe1e7c19182e7045234e2126c7e900423c7c13f86b3009605a416183390d86022404586730e0209342a6816d0dfe0c945ef8ca90f3e09ac1918d4506820b9c1b2905f1a71093613f802100962bc449088630a322bc41268e770a2e23b2126c0c9018e0d420b4caf1110a22a44408d8110be1b3c19c86c3011e0234341887b0a961fb440986e710b6217c19c86c30a96203479686cf0c7e18cc450404b8fd2008413f86b3009614ac19c808f01120234045816901e21f5448b88ff0cfa024c2ac8bdf02da24447b9853e82d31fa4010827f0d66012c29585570d9e0ce4361808f011a03c43ea88550ce61fb440981691216319c4834169805a0064047808d01e21f541d3827f011200a4045809317be05b40b485410d7e04fc16d41698126155c19c86c30fda204c41287c5011e02340788f1f011201fc045892912460e347938c09179a105c6138be10a1e0934085844308fa05a46e8485585861b3c19c86c3011e0224046808b0cda19bc34686bb0b96150442a867f01262f7c406816d1fa2212e796870c8fab023c04680f1011200b400c87d48a5709fc0478089005a0064046887f0a5621ec07887d58d06330a295c85f06721b0c2aa87a10fe220943ea808f011a03c4443838d111a18fc2f386af05be0494260404b8fd2008413f86b3109615942ad85450e0a0b0c36783390d86012c29548678d7a0b62295c08f011a217c43f8881093a19bc2e58f3c80970b0c19c86cf0d8603240478089011a00ac04580f10cde172c2ec82310096215433f80930f423cf45ef87f10a56244449489230c7e0e342f348559a4623fc79e849d1201212e2a2870505861b3c19c86c3011e023448a884b0abe248424e80f10cde24c42e5867d1e79212e13f8885120a024c48a808f011200b400c808d01e224c41d3838d18311ace5f688d1122a231416186cf0d86219c287884b0e0a15142b68561120a248424e808f011a03c433789310b960e34359884d8faa12ea425c8d1122a219c46286cf0112022c0d981251eda1ba449040218fd209fc42a884d1096008242fc08f011a217a425caf106721b0c047808d17da220442585471e82204c3f6885f8cfa216e0788886804309fc42688a3004215142a785471eda2442010c58d0672008442f850710b5217e047808d10be19f4078891690b7078c19c86c3011e022443987eb0b3e11ac79388130fda19cc33f8d23013b15b421d40218b1a0ce406580c9018e0084044808b035a0274092885b0cfe2c3442f48a384fe213443f854f0a0e228a454c0cb0192023c04687011f95228e19c86c3011e023407888870cfa2aba426c58d06721b0c7ac887517da3abc45f854f104a1f543f588510a9e0224045884d03c606c40d68561114521362a7808f0112167c2cd8571115215b42b088bb1182127442684ba9153153c0478089011606cc29f88a3824a3484460485584fe228c45488bf15e223040b6818d0b1a031c05e808b10aa2142454c8a30aa616343f483390d8609fc454867d0dfe1fb43cf881311563c9c4568f2f02da3f9a456c08f011612ac7b98542915709fc3f488a30d86154c19c88a90cfa1fb44098f410dfe1e7c1618af1068a0c8c0b688629153023c04680f10b1a032c063808b122e2bc4491858b02da15d46aa48a38aa61fa419c86c3011e023428388c911461b3c7c2881310221fb479686730cfa19b45fd88a58d1a1c32451cf59161a04a442848a1811e02344a185d90ce21a341a2870c913b1fb440986ea90e70ce4361881b104a3c9c7ac47e984fe224c3f488a3113a21cc2ab833b05861b3c45288a90e2a22b436782c311460cec2ab88a5114222ac69748ad9152155c19d8565151a349a452c6c3011e02342838f8510261fb433988ab114222946028808914b023c045849b093a1dcc452489d8d9e2344454889d093a344c2b088a4913b141c2a7808f0112022c7c2881310361f3c3f58cab097a12ec0f181250b3e06cc2b688a1109b103c2048c1c8fd309fc57888a50fd215ac2b1887302da22b23f4caf1114a022c42687e910e605b445685191aa6145c44e48ad90e6213406380bd011622a442ac20303ce34923f4c08901162f3a13fc31704fe21545fb8b23112632cc43987e90676)))) (q (q (q (ReplayFast.packedGroup 6 0x222e034849f00c6019c59a806515ca11c424080cd017e222c585820306aa2da40e382e70532208c57c81a1033e2ab45648081020e3eca445c03900d2127c0318b850a3e0194572847f11ae054c0f38ac90276222a423c68b014a10fa24fc471090211fc01c83cb079a0f3c1e189490dd6204c408881b0f9e3cb43f588c51236153c26184bb0b361ab424f884702a621b2423c84700ce0194031805915ba1c3c38581bd053240da462c8c508fe0f341e584771212235c251803912921bac40d87eb1f26222c2b49021072e197a462c03908fe0f341e5847712120f0c1e7806316ca2e841628b7d20522b4c46284c911ae054c0cd835f2001231603183cd07960f3c4628ba091db07047d548cb819a008c79f8184918b00e428f48bf80b20b9c14c883f1b7d221e3778abb1536064455c46ef8dde2a840c98aee8ddf06540c78a9e8da32314461447580d2018c56983cd15910b16034806500c62bb41e68ae4833701a40318b15079a2c2a035c67d033500e6035803911ae215a035c2c500d50c4e0348313079e0f6c645431380d2018c56483c3158d050e2a38fd280d70c4c28d8313117e1bcc01c8063004e005c44386d100d60e940a188ef122611d44974143862600e437986d10dde17ec0a188b5118b11fc4654143804e005c1d2806900ca018c02c821f15c22d645ad8143088a0db41e183b71082239447987ad071e1c62377c027002e0e9403480630dde2314476822316b22d6c1e188f691db018c45a847587162d62035c039117e221c36883130de6140c0138017074a23b447788e511e622d442080e90c62019402c8221043e01ac11a88f908ea19d447f8385198a05140a18fac91ff153c6738cbb02b23c1a476c06911bb0f3c1ed8eb2910f0c4c45f86f30072237447680670e26009c00b8e31074a221c1d048ed81d2033405f806900ce01941ed803f199e38cc0ac8155088a0db46bd8c6f0766080c0d387ad031a300c39b908491bb019c0318b3091b7009c00b85ef07491b6e36d831500fd22f611a8239117a0d6c6f648d980d201941e78d0902b236ca46bc865112711fc43643138e2634aa162c6db06260b12368c65311261b4423f88cb044625022e3c36d0b8d2356034806700c62cd46e7823f1c49234e36c8884919b01a4033806307960f9459a48c780ce018c59c8dd3047e38a2449c65311252316463822312752306119823516a522f60328063199a2c9c0ac8d749113019c0328063167633640ac8d84910b01a403284a309f91bbe48c822311791b464618223126500e601c8e5901a2033403480650b161b6425584fc8c832d840ad8ae08073190401c86ee8217089c3ab814e81bb3cfc444403980720c5c368403981a203342c585210a3602fc0348065004e005c1018713031a15843838875062e221464281a7033e1a041d288c11d7a33b460f8d511d6a00e406e810b03820f240b988e51f623aac71a48c180c62d7a442c06500c62d7c0aa8cec8fcb05646cc46ef862e1bba368c0d1017e125c44246418c82140c28d886510ba1b442a785990fca3cb4385868f10d91bbe43a8ecc8c8322fc37786f30a0621ac3298e950c8122fe18b88bb8db201fa458c2e71b4d22be0ac815f187922b638388ab8ad615b41d048a390fe21a2166c2cd061d228603380631142228c454cdd3047a2c92451c06700c608dc1218b389143019c0318b9b112b399c11a8e16912722d411188f691231a24446ccf505b1221e01180170d0e1c1c2b6813f05bd0b160338065058a0c2a442c06500c633b45af81591b29190642b886d10ca21a4320885c910308d45cd487f80d2019c2e8862a90f701a40318b5b046a37ca43bc06900c62d6c11c8e7c8c83153c3208b9090eb034405f849690e71ccc3d883cf0766001c039434b837a0d2a433c5610369013e027807a90c73d9c1e047cb88ce0f0239dc377080914de29b8f9884a33e541144171863a09ac12881710006003c3e542518ece3ec480a873b04a2001404a485f8a5205da3e5c28b0f95216e0e08fbe90ab0d54197485181e60684053437f895a0dfc360483d8526089a3f4c1c7029d1d8e0e0810b031e054c3b147d58362187c0898f9883ef07dc33946f780ce08ac01580d88d67204c3f785e68ce7159c2e246418cea153c2828641071632ea295c3ff0879105e40387c3082d1256165813505b911f62a385750a590fce2a88fc508210e9e34580a5050502be02980ae864b023c0468e7e84df049416f424f85661a920fecbf9004104ae32c807e81932c8c010407f8e261bda010c0210256237446d827f11621b3c698807f0d86225446c88130fda236c44a80c9017a022404682bf056a303c1378e6e80ff07f446b88d110ee15342ab807e83fb153c2a3807f91a62bc446a402184fe07f438a804b03fa234403f802104fe22bc448824f04e3159438a9000849f023c044808d0116243404980f1049e09c4496424f927e243406480c7011200b400c8af1123e0e9c1a8838d068a30820fec021025609fc0fe824f15e224b4457808901160c945ee8890864b2434044808b012609c60b68bde849f032c05e808f011215a43418f7e83fb008409588af067224e403f82c3123e1b1c2a781fd049e252c33c808f011a1a0c33785cb0bb23cf436a8946849f023c045849b093a1dcc49641fd819602f424a81fc849b) (ReplayFast.packedGroup 6 0x1a1c32f46f5804e005c1d2877b0741180e0338e65046a385223ac8d71516235c37a88db126600e449b863b08ea010c06880bf00c6240c81486029207236c01c865c91b711d401c80432052235c02186f508ea236c545803900c6244443a8b77126a11e44818ab90cbd244623a8039008601a436e88d70dea236c3188a8b0a0624dc06880bf00ce018c1e18497126a2ce437588190e4e197c2e8862f0d1a24c411986a691b72a2c01c893701a202fc0319029151a180e5be83c3092e2e6a23ac6f511ae236c23a83cf07aa0f4c48880670c0621d4731447591b6235c01c893700c6251c44289330c7611d45d0494791b61bd446b806700c618c423a8b3b0c06244644289328c0700e449b86030c021b946c4881091b71bd446b8039126e034405f80631226142c46d891116f20f0c24b8b969223019c46b8039126e244c285806311b62cec0328aeb00d20e0c43a88170dd6204c40887cf1e5a12fc24d86ad09fa1b844a3870e91b7235c01c89371226142c37a83cf12211bd637a88da859b1b8416648db91b6235c01c8937151a2b0403480630cbe2e22560c06900c624dc5468b8901a202fc24b8935170611e44818ab98d0e246a546c64b1269236e46b804300d2018c46d846b15721334466847515192ae62358039126e01a403189130a1640a454688cc91b7010c01c887511b511d646b803908e9236e034806700c639445c1902911b52abe1738edc951b2e1446dc23511b5233603480671ca6233472848db9c120f9470342eb85d60f941f38f1285d73c2c1f48f0e80870bac021806900c62b2437ac8d715150bae021806900c62b241758c9307ce0f941ed806300d22b240328c39192e32542d48c5902b2326464086f310de2c6442e857d10c23fd42a488130f9e130a34ac23518c90bae031806900862b2464b88750b4a32541ef8c8b00c601a456480651872169464a815d0b5a31640138017163215f41d088db085631340d682eb1779010e06880bf00860f3c1ea83d30dea328c650869519491bd602188d70dea2a2e0388864928f0b9c46146f580860f241e983cf0de9236e06880cd017e008c0c2901d0c3d224e06880bf09251bd603386f518ee08d463546f59632019c2be889300ca009c00b85ab0b4a16b46478c3f18ba236c1d081590856232c5e181ad18a20bae0c888488087018c5618ad105d600e436c851d0e222b3c37a83cb078a2a7c5668043158d0bae0318ad111ae018c56182eb07960f441e28acd15a62b1c54f804308eb219428b89368087018c02c8027002e15f458c8a8d0b563d1446d83a115762b2c55e84070856232c043844b1536010c55c42eb80c62b3c26d84e305d62c642d085a50b4e251a175c063158624dc43a8acd08ea11141e68a8b155e41ec42182eb12652abe03180ed01de2aec1ad8ac0951701940318ab7038e06ec562835515750bae0318ac3153e019c55f8065156e2a2c02c82e505d62b541608608953f018c0338abf05320a34107cac506a62b02106c20f041a1c7a175cfc31f820ee4008837306e23ecc1758a9e85cb180414d8fc31f820ee4008837306e23ecc17582e5153f1b9438f8810951b16a42d68acf07962b324a3cacd062611d446d870691b31ca437248d780c6163424088d711b2250e43a8acc92831ec47e08f6b1f8600247ed48d98b1a235c24080d1017e01a403188d9092e2e0a49dc651128924e61e38b7691b3120446b88d91263034405f8063092e2c92451c86f1f0a3e4437586c910d618c432288a291b3235c06880bf092e2362496c5d10be5010e021882e925318ec322893a92471aec35a84fc9243008c00b8f3f027d242e37583ef0f731ee440d48d9890200e406880cf00ce018c59c88d9172e14444858945123f180434e8b9c91b3018c240803920522ddc1e38b9b11b22d4448b891b8cbe19742e885f6922f033c05f865f0d120afa46cc06300ce08cc59c48d78902236446b891712360f2401c902901a202fc0338497046a391a48dc0d1017e01a40338497046a394248bc481122e0f2406880bf00d2125c703491791b2235c01c90290902034405f84971c0524562e685e691af235c1e984811223034405f8067092e241673182351c25235e01c88d70902034405f80691209242e2888505123a221636e8884920b125c785462d892e3282314c62d0d6a18a246ec56919052366240887500ce224e63a823518d1127e75e83c91d69120601c806900c6127c2408b5b07ca237475f889320523202449c49f00c601a42408b5b00ca33a40aa88929117222c694819317dd222e0ca818f17c5120644583db07ca127c2388477090211fc01c806900ca224c482890b11b240a467c81591b51242e06680bf00d2019c0328027002e080c0cf81a906be0d5448387070d060e8c67c8e4512133b544118d5a920f1c1c3438908920b224c44583db07ce0f9424f8039019a02fc03480651216241c101835f122205546848d0d19f2147c26289049223127c445889300ca0f944858907019a02fc1af820307ce00e40348313192e326464a84db0a3e2416482856b121b17bc383490b82be0564620490780d2019465c815518b1241606680bf004e005c101856b06be135c3838683074524062518569193d23fe365870a91ef0ffc33448f385ce0a646df488b8072222c46bc5110a2621ba462c5390b15)) (q (ReplayFast.packedGroup 6 0x21bc40c86ea890701c424144bf851a20ba241c3d5079e0f2402181ab161a034405f80690c06120c24f849708a21282241c043161a06ac1e483cf07aa180c22880d1017e128424b8c8d03560f241e783d501a202fc0218b0d08a2180c25084971df615c42418fbc89430724281858d0a3a1464437885d0dd6204c3e784bf09421274302cfdb0af61e9c3ad44839806140c034806700ca1b74280862b098e1bcc241872910dd180e033806519a208d466344838a06217416b8c030dba12fc24d86c0841f01640728159107621bc45f8b908357010c2b8806900ca2c34013801703560e8426285010d72133416e420780ca018c0df81c915b106ae0218b0d0356133400b8bdf004e0e945678571180617cc37990290e2a180a0d5c0430c0a2c34241862d0aca081c10783d503563282107c40708a2019c0318059159a2afc56984190bfe2b2c40f836f0f5a1ebc1fa4207808618145868bdf090618b422883830a06018c31886f30e4a2b3410783ef085616e43db8a9b1576206406f86eb1292081c55e4725961a2f7c392862c91b32ec411c8bb48e4b159437986950e4a019c11c823f18c11c960338c6d046a318a34ac917205518b6241860517be2c3434a83d50c5a21d4379872518fa245c81584c91ec91c96033823918e918b606880bf0c591a5603189428907010c302845117be2c3403183cf079a2b4c34a8397090616347b2448380c6083c55e8397153e019455b81c9080e0164241848701c603b454d8abb08623d942dd8906890f1c9424344838906081a107c081010e2a6c2128aca840f018c0338abf040e2a7c0328ab7039201647e1877911b2089c11982e7041d236606880cf00c617ec347869d15a91a5630283cf17be0f340318ad320de2c32302c60500d2018c56480670d2a31c2302cbdf161a009c00b84cd07422f8c6648bdf161a133400b8027074a2b3c0218571074201a430186f1180617cc31883830a06019446c8bfb124e24ac48786cb0dce204c40c87cf0fc612fc24d86af0a021b74492868f0c092fee58684cd002e009c1d28acf008615c460185f30c622fea394c7290dd5300e03480650d761ad42804bfb961a2f7c0138017099a0e8430186f10706140c601891d0a92130c5fd87d298072c341c185030d961b9c40c8bfb8f6e2fde03883ec91b32174437886d10c2152426186cb0c9623625f7c7070de2147a5f1d0290de2180a0d5c92103552f862dc887497bf010c2b8806900ca0b6435f86b90a012f7639484ba97b708e474b4573847215ca5e5c2391d0121de43b8e3297230b947ce43d187a20f745b94b0d8bda010a545ca8b07a60f3c7654a8b9d7e0f9475e491192223bbc1f48ef292230f7c1f08f1291a70f241ea83d31dfd11d61e984748bdb15c472c4475879e0f547904043808611d42f68b0d0e2a234c1e783c907a62a2c4888b911d960d6c2e44b91879e0f241e98a8b0e2a2ae606880cf017e2f742494a8b97963bf42d18ef692232c3446984750bda1c5448883d3079e019c73182391d3d234e02184750bda2c3438a80691572233446983e51515234e03482eb1e160f6c4698eee95732c342f680691572019c72982351c11248606880bf12412ae658683df08ea010c2f68ab90b461c5406880cf017e01a42498b9117b6161c5eecf5b057d2f6e0348067047239125c8c0bf01a2124c23a80430bda2c3455c85a30e2a10a43834ac7856608e446a4ab98e2a034405f80691e220f7c1f28ef11e1a2b1c55c4b0d8bda11d4021806900c62c3440b8b91170a2e0c5c483d717b62dca5c8cb9100c6019c5ee8b3b172e0f0c5bc8bcb164e1c542e4835b04662d4a5eec06900c6205c1e583c517362ddc5edc71511a52f3e1198b5091af1cb47fa48d39796235c38385ef11a5235e013801711ad2f2e0138017099e2e662b283a0972301a40318b5b16c20f2c5af4b0d81a202fc586849296472e241e28b7c961b11d42f68e590b56168c8004af184662d32577cf531cb1234e44288d30ca92b1e0138017084e133c1d04ab98e0e248621484928bdb11d42f685b10b6e244606880bf2002124a301c4cd15e117b630184750086018c0138017157217b45cc83c316f613341d08acf0e2a24822f6c04308ea180c55c8ac70b42169c2f683c300c6009c00b8aef12222d62578cacf12412bbe0318707159e2df43798ad18d02197a567c4cd128d17b655c860300c6010c23a8b5f158e2e6c37985a70b421c1c16b84e309b617b2563c063004e005c1e683c716ee2e6426683a1128e169c4904ab98c0611d4021806900c6009c00b8b83170e169c55c83d912222dca55cc0630c0601a45c384db0c06018c0348b8908ea2e1c55c8042958b15246534ab980c601a45ad86f30b4e1684271870705ae17b636085ed0cbd180e23a86030a320f241ed80d1017e01a40328ab90b4a16e42d885b71a1636d40ac885d0e0e0e2c249868710d12ae60348067151b3944545c2351c0d21ee43d8e328c0711d430185a50b4e168428c806900ce1c1c4a38a8b079e391411a8e009517019c72382351c05251e0138017074a1a1c1d049319b520f3c6d54911899a235e1d288d70741240e77c85b91b59235e34389208c0701a403386031caa08d47054603879e0f5430185b10b6e146446b48db9db20d4c74848d781a202fc37a8f011d6e1bcc383877b8926) (ReplayFast.packedGroup 6 0x104021815f01ca07b40d0c0cd031a008c03480430082025444581850ab6065460d81a1124230941ef83e1185a30bc2d286f3099506867a987070b6e396204ac18f031a033405f8023002e02a42b2842b083e02540ba8184812b01a46ad890707be3582020c06900c6010c0328b5b15ca041c0208b85012a2c2c0a981bb1fb63ee43ba81a106262e0c2d8846d01be0fb2236c5b10b1a018c034806515ca06ec0a981ed032a0fb64838aac86271634031806900ca2b940dd810702a63f6c7dc87750eb61e9c06680bf0046005c07681ed031a06540c78aad15f202a4053818508da1a2c29087070b4e2e1c223857a8343018c034806515ca010c5ad8095161606ec08381531fb63ee43ba8875170603b416681ed031a06540d08aac859b165424041a180c601a405f8017014e099c16681a116850b36076806300d2019457281bb020e054c7ed8fb90eea1d4c7e78067166a033401180850526082c6e8900b08e20c640f68183031e2be20d0c0bf002e029c033806900c62cd413c8af11641025e0ca8096825f02141058718812f037c04b409580d2018c0208b8500ca2b94083812f012a21d45c1409580c601a40328ae506aa2da40e38067166a0d6c5a6828d05ce025407782cd1f66208c0408af903422ab2166c47108e624d2097c06900c601045c2806515ca041c0ff809580ce01a40318b3500ca2b9406680bf004611bc1018b8706b60d542dc81c9169a2da45c1828d01de0b9c22388231f662be441f82cd030501060318069019a02fc0138017008212d428284b916e60e8404a812f06261594101412f80c601a40328ae502ae140c0668023025e219457c84ff0afa0612189c947093d06962d78e58812b010425a8027002e01a403184b916e60e844a3806515ca055c083856d012a127c09281b4812b009c00b83a10ada251c033806900c62cd40328ae519ee10ac0528b811706021c221902b169a0a340778dd103760704585885115f10106031806900ca2b940ab8503024a033401183ed00822ab404a8af9030a0694641885c812b018c034806515ca055c09283ed00822ab405f8017012a02a4053812f06261a2c24fc35f0e0d0c4e0348063085a10c45c183d716e504be031806900ca2b940ab8b0b031e212204ac06300d2019457281570a06049442e856b19050106031806900ca2b94083804115f20704831831280830104031806900ca2b940838067166a033401181851f320634097874b0e9e1d4439c81cf1fb62da405881bb065602545858b4304d60d6c5a643ed8a0601a40328cd509fe15c42be803907d7244c288891c862701040c9812e85cb009c00b85631731081e0ca8e70808b1b943dc83ec8087034405f8045092e010a0f4c51f0ad206ae25184d680870fac0d5806900c6010c5ad8b5907862d7a021c1ab07d61c741898045161a010c2b8806900ce019403180590de6127c28f8207098e207c28086dd105e07a45c58b73166a2e0c22a829b01da1654421893315821a3c4978389090d07a60d583eb06261c7458686f3008615c40348065008a147c26385010dba20bc24f881f040e18c4281806700c6114439481e9078616545998b7f0c0224ca0f4c06700c6016459c8a8f173a1804499886b128a21140f482e4905f0344067869c903f01a40318b09161e0f0c585471d80d2018c3308b7317060f645c446618e4a2df41e18b9a893f0fac0d58313161a033402280bf040604ec7b2404587d606ac5868043019a01a4032806300b2163424f882f1212207c4878b7316162b9456485b90e3a07245c18f9f088e2ab4040804501c6103c1ad8b4d051a121c04c86a104d62e2c3308b42921f207c031890f161216e438e87250a3a2b445be490f80c6243c2dc83c7162a1bcc2db881f123f1c1c2b884ca921f0db41e1845101a2033c066806300b20c4c3948b0f03923e7c558835b16a2243c3da83b90bf6247a487c081051a03843a44909905e0fac0d58b0d00d2018c5ad8b59160e0f0c2dc8b5e920f16dc38388bf81a202fc2178492912701a403386dd0c5520be58681ab07d6010c2b881e3103e1fdc38085c50d06224a40fc023002e16c42b18567027e0c4a394c06500c62b8c1e18ae88e4b0f3449c431380c60c4c56644cb8e021c1431685c4890701940318ae307860f1c574848315d9127e1f581ab161a01a40338063166a2cc459983c3078e2ce459f84838b6216dc379872487d72c34034806709060fac1ed83e1093e38cc6388e511cae1bcc43a84cb0b6e1c963168706893f2c3424f87250e521dee2db85b10e0d1ca643a8725893e0fac1f083db090606ac58680691d7a1c9478744cb8046005c265813f0ace147a392c6f31235128636e8500893f12841f583db0356034405f80691cba127a250c3eb07c2120c2508069046a3832250cb0d07d60f6c24186f3122e1284316c0d1017e1dea250c06917b50fae24181ab161a010c0348eb319160fac77683e71de61bcc31684a11b5216cc2dd870700d2019c722891704723a2a250c0691dda111c0328cf902b21282316c0691dda111c074806519f218b4498859502b22192316c06900ce39140328cf9019a02fc1018355033e24221f5c0d1017e125c03481ab0906019c722823d07d5180e325886c87d706ac241806900ca33e458685b91b5205642358eb30a063bcc1f586f30f6e))) (q (q (ReplayFast.packedGroup 6 0xea62dd83a88877251c0138017074211ac06680bf08763d842b6851f04061bcc0cd45af8e6a0dbc38b443b804e005c1d08947087516b6710859e8b5714e40c243ed83760fb22d3d00b202a3c120f5c0df03d5168e06880bf0de6245c24b85b1205515ce0dd8107200a02540e788da898f0f3c6b98067046a360a112c041079e001c0218107044a13241898803004e005c1d084070076019c3a98737012e301c11a8bfe844b151402083d5079e0f24003850304de010c06680231df61bcc112856d0abe15a40c28d5d0ec6063c447887d0dd612745ee44b98f9e12ea112c04107920f3c0338e47037603942a280430076041c0688059004e12e42b084051dea021c225836f100637443a9875b0e321ed411283b88973001c137804107920f3c1ea8efb0de6019c72380e50a06010c05f8059002e02a46148081032a220c44786eb10361fac2cc845111e608e476b83531d19127e2948762883f08d46f5430f856608e4463412f8b4e1c1a003c12f0082001c1e783d307920c3c77b82e504de1c542e4841f06b63a7a20fc0670472398a187c12f000e01042f6841f0b4616ac1e483d300ce0c3c09780070bda107c4908f52890306540c78be6883f01041e983c91dfa24841f5c2e50fed0c3e7248ab90ae504be06880bf092e001c02083cf07a6019c48240b58aa635243a940078082010c0928063025e0f2c1e2800716ee02d40f6c0d1019a01a40328027002e13fc0f683a119aa162a05ac041025e0f141e58063000e2ddc021815704de0b9405a886f0e221724186c06700c62ce4592835b179d02d6097804302ae049428584c6800f010c0978157008202d400341ed80d2019427f88dd0ae200e41f585050a1624da05ac06900ca13fc2b885ad03d9001e0ab83c5020e0494034806500c613fc2b881ed0b562c642be830d161206ec7ed87530eb63ee439b87b50eea02d4003430d804e005c2398921034a232c1d041ed90ca00e4288886e834b049403186ef035a2122003c3c501a2033c03380631666001c43586010d3a2dfa003c0d1017e018c2fd83b90926001c1b78407012e2dd420f8aaa816b019403484ff078a03340338063004e005c05a83b110d6221436e885d09fa141428586bb03da21bc315818d031e194c18683a515ed04be02181070082049403181a5061e2c440dd812f088a0ec42258b9710d63f6c5c788850ea616bc42e873716f20e1c0238859012e107c559412f834a018c021830f10762c440338b3b04de010409782e716de06ec03380631676041c1a98b53051a0fb60758dd0825f20ec0dd806300ce2cec08380cf017e0164407875307da3ed407680df01d62e5c5598b5308e62de41b68047025e2d1c13c82be87db019c0318b3b051a0a645a9835316dd0c3e13780410972018c5cb8043020e0694222806700c62cec02c835b06aa2d4c5b7828d01de0b9c0e3883b1f690696031826f0082010c0a98b11034a2de41e183c7172e2e8443a849f0b690696031804302a62c440338b3b04de049406680bf004e005c1f68b97034a080c1af835516de0b9c456806700ca1c144a384d30da21adc35f830e834b0b940318043024a054c58881a51906251a0d2c1a50e0d09be137804288e7034405f901c8627009c00b843108e504b620c8492812b07247ed404186260104021806500d233a40aa8107012a18b45f08ebd01d204b42d48ec10392111c3a5848106b239f2240c0690e7104b6189812d06260104021806500d233a40aa8107012a18b45f08ebd01d2120476081c9088e0d643a5c06500d233a40338e3300b20c1c754829905ce20fc7da4481862601a404a806519d218b45f08ebd00ce38cc2b884810e961d3c1a082e7060e230a3a7c0691cfa0d64754474b808201a4189873980ce08e4719462d808201a4189809509722a2a2d7c027002e10647a28cd507410fb649083ec8b0f033405f8017040602a42d984330fed132e2b581aa8627010404a835b0625131e58c885c897321d42d68e58893f0c5c316446f88de0f6c1f08f0e88df3bb41f38ef287db034405f85b5092d0256020809500ce01a46bf82351add025604a8313008104b6034806710ed0256034806710f60254166804107ce0f941ed846f07da010c0af80e50076127c08381bb02590b362c682cc893f01a40328027002e33e46848d0d0de622ac34a409587da0254020804300d2019c0328ebd1ca2341c0838353155e401a237c3ed0082010c0af884887db0254020806900ce2a34011818d019a010c02083db07ce0fb40c2809500d2019c23788cd1c66391472b86f3093e1a54189446f808603340c6802300820f6c1f383ed030a0f940ca806908de306c6128c2f185a1bcc24f86950472304a24fc027002e157c239c4c9074111c62af843a88df033401181850082010c09280bf002e02a4053868b06260b7c2af902a87db063c0c68069017e019c00b888b1a7635346ad80a9086210cc81582391a8d06861668882812b02540dd806500d206fc68580410086057c09288751ea6168c0d088bf036a212204ac0d1017e025424b4313958e01a446a82351bcd0256020804306261dd41f6815f00d2019c032809519a6041c8064095812a057c09280d1017e08e423688490926033c05f80691b6210ac15f858688db16c448343ed8082010c0af81250c3e068442443138b1a) (ReplayFast.packedGroup 6 0x5606e8007008609bc0208063002a054c0988047033611ac2dc85b70b4a16c40b9419b80860104137800701ba00540a98047103e16cc2dd87070082010c00a815301ba1c74137800702622b420b9cb1316120f1c48f820e8263018c379866108d62f8410783c71611011e09280d1019a02fc023851f0946135c2b585690406124440f401581ba001c13780410086005409880470a3d04c609280cd017e018c01180170946135c2b585690aba080c424818501521bba023c0630de621d43304015800e005428e886e802b037430180070a06010c0838041024a2c6442e86eb10261f3c00a83c3088a06942c6806310c215f45bd81c90c09005600385030c061bac40c87b71022010c0928b1910ba1b0c41d81070082019c031805907de0db40238387096e0e2c42c88690d0e1b2c00a877b16710056796820d002a3dac04a81cf0e1d0376003850304de010c1c1819b01ba18c4379817302a621bc485800704de0374379804302e6054c0dd810700760b3428f84b51fb61d4c3a68130859b16340b980e50086054c1d44173800e09bc06e86f30c62066c1c18503008601a40338027002e0b34186817310de0c3c1d285d10dba18bc43686eb0d1a20643db872707de1a9c11c823f1acd0c3e003826f01ba1bcc021819b061a05cc31883830a060c3c1f787b71032228a187c043024a00ec58c804304de001c0cd80dd061a05cc3798503075d0c36137800703362f84187830c875f02d424c88a2861f0d6c187841f118d0c36137800717c2066c18642cd84de001c06e86f3059a0ebc28f835f09921c1c2f78654875f010c0928b19000e16ec17286f4859b001c13780dd0de618c40cd83830a0601040218125004e005c0b9886f10d61b3437288131032206c3e787b70fd60fbc01d80b5163236ec263885d083205d443081a58a92127425d40b58a06041c432851f0b3a12d42cf80b5012905ce06880bf00c6055458789210ef6125a06ec19b000e09bc0208043024a034405f806700c606940b98155041e037428d82cd075e2c0c58785ff128a24a41cb8b1909210ebe033806317c22ce42ff893a859b055408380630bf60b341d789210da22c3c5c6844b06de019c0318b3906aa0ee45b687b1038e0b9c7b5814e859b034405f8063059a0d7c24b8b0e875f055406e84c90e0d03760318027002e0e941d08947075e03742e88892875f1bc428f82cd8b6e16ec58740dd80ce018c10780dd0bfe2ce45f08b0281bb246409480dc841f018c5cd8be1162905ce00381730a3609bc00381730dda06940cd83830a0601a4032885d0a3a219401c854f0ae2140424d84bb0f9e1f9c2cf4173907606940cd8383000e140c02181070082009c00b886f0d8605cc1d283a10a3e161c7c2881910221edc107887f10d60ebc1d8863b07de00ec16681c9038e235a166c58d00ce01647ed87530eb61e9c38c82cd17c210642d28d871b8a36f410685250af50b36034806700ca399c6e0820d0b52126c280420f90de05cc003851f128e0b940d2819b0dba21ac31d877b0e0e16ec6e04173834a066c00385030086041c03480650992131416688651146204c40d87990fd616742cf85710392025437e85530a8e14043a9884910c21b847d78b6b109e05cc7f38852834b066c1c180070a06010c083812502a606ec21d858d034a147c43788a3096a20647ed87b70ea61d34107890110d219141f7803b0261083e21d804302a6001c28181a51146206c3f588190f6e21bc361858d0a3e13140dd819b0706010406880bf00d2019c032849110b215442cc857108a2300c28088930dc221ac31d83ef041e399a0d2c43b0b1a010c0a981e3000e09bc0348065004e005c37686f1007215c428d85010742251c25588cb0e0e109c1898225034910ee0218153000e219428e804302a621940dd8383000e140c0838041004e005c43782cd074a21747ed875b0f4e161c21d8f8508a215ec25cc8130a92127425c45878d921b3443f886a8877001c021815310de20ec0dd819b0706140c083804100d2019c7c2881910221edc796870f0e161a34229829d0c52374443580e50bfa0fba166c43b0085066e021819b02a60b3407683a98376041c8028fda833701041e683cf000e09bc03183a90b0e18b40cd8aa10de60c4c34a8b0500c6019c2f68b028c5b033405f8063004e005c101835f0c5a0e841d184c90e0e17bc34480ab156918b61ad806700c615b43838433154a2a9c1198aa28b0f0ea402083cd079e001c137806305ca18b42dd87370b0e2ad239bc6f30e0e1c5e2f7865e8b0f07fc2c3462d85ca0f3c03380631606066c379862c8bdb08cc58043a98082001c021826f024a0ea42f68b1909921c5c1af835b0e0e1cdc83783cd079e019c03187348e6f0f341e7806700c617bc39acb3f16aa08cc595471789920f3c013801703361bcc39a83a30bde1c5a39ac46b1efa1cd22f6c007008209bc1d484c90da217b41cb87070de20d7c39ac3cf0cbe066a2f6c6d10bda001c020826f075213241e7851b0e0e0d7c38bc09100c6066c34a8b01050e2c1413988a708ee227a368c027002e108c34083a28bdb010c020826f000e0ea421dc12516310ea604883cf00ce018c01380170742251c21d842117de17b437983a9160618b6580869504662c122f6c3cf128e009c048843b002e0e842108bef0336)) (q (ReplayFast.packedGroup 6 0x2aa417c01d00660e82416ca370aa2291a412c49d1edd205e40b87fa903f141c285850f12f1205e284850d14c1141650c85051409203e505850b13f91fee4cc89810a0a263a3fac45b07f210d23f3c089011e02f40658f7e8fab001c42b47c59c722f2c5b047b98ad6128c8104593853e3e8a2c8c5911dce165c6d245918b2616446d047759b463b942ca8ee885ab0b4c16a80348ecb10f407b84968ec739e47fa475382ce14c2209c47b0126104a3a7c05101ea029a3a6c55d094a134466a837700aa0e8a3a5c6dd0d811cfe7c7816718611ce633e87ec8e6f21343fa4729871a32ea392c5cd0d9a3fa238ec5f90be60e6c5ae47198d8e3c5a13ac78d04e9105604988250f8a105238bc7170e32270c2a889ca8e33154c2ac8a6e8e2f15542a7855713891c4622b85be8e1f059c6a746f581460a0a36bc6d70c5d1bc60b689ba8c8b18fc32289be8ddf144428a897a827315a41cc81388ddb05ac2e146d1800e23f2316c6750c591b26804870e8d6712b401a46a782ce06ca352c56d1026206c3e787eb15cd1a561c184828b6f16dc41b46738a0e142c52f46618d1e18dc7ce464f83aa04640c2463b8202125a319c63f0d4918b631f889c88fb14145a2847c8c0b33ac260460388fe16b223ec49d08f917f601a82d503db12bc36041cf839e07b22f6c29d013117a615e82868b771cb47c245b7902a3fd22dac68f1dc516c60e680d88b5f1fb44098ff48b5701746df45a38a0a141c533459d90261b922c3c00710f115ce00388e48a6f159c3ea4171851e05c2295c6d31b6d005631980148a4b03a4439451d83921d9228dc0e91059083e235820e82e70cec0b940438d0a010a263c3d50e4912fe4698910838b071442f44bb8abe14aa25cc4531e0512de0818ec8896b0a8c77044998896209a236c56108d90fae10983ea812f076404b449183b216aa241c56d108d12062b08b6a83df04640f7407981f601e223ac6c31e8111ce3408c4e833707640cd40418c1a0102025c711009511b60c0853e887711ec2cc443383fe19ca20fc635043619f42f4441b854208ba20cc73f000200342e043eb85e608b21e2c7a9001a0eca1d8c6750bcd0ebe2e986810be50ea672f866a870f1aa473a86ea86271afc185430f858e0cc2186c0f701590bae23481df0b150b96105883c859b254c4a7850b12b50b162408bf31a5909be4cd8985071a2632112c10301fe0c02107c3cf08dd081e326863914d5073e0e7881683db073c5cd87fb1741073e23a82ea8343193c3268a668337048429b4199894a14f2071c0e3089202620b9c54d033104262ee803481bb18443e540b581f201f204bc4611189025634185df07fa19a2023c6dd0c49010e12f828080831ad435d8f9500770a8411540278cf6179a00ac6cd0b9a1acc373400781a202fc03280430082001c00a802707a60f3c68b8497002a001c020804300ca009c1e983c919fe0f3c68b847317a6049401d8cbf032a057c30f88488077009c1e98065079e345c1e48cff124216d2013c06500c6049457583cb078a2ba4571892115de07b200ac06500c6001c137804100ce025401d801515ba2b641ad80b515bd005603280d1017e009c00b83cf07aa011c2488015197a34641d083a306be1324486404787920f3c02380cd017e01942b68097040632f204bc06517c2109c65b404781a202fc24b83d5079e01940338cd71a321bcc34a8ccb0466338a01dc09500ca001c13780410086019c06e803b07920f3c1ea80470336025c43a8cd71a321bcc34a8172812f101c032806700b21c14381855f1196025c213841b19a2340c5e68cad19f6168c040844b097e337a04bc40700ce019400a8cd717a232c42108081012e042468785af1995066e023819b062610b400a419b81a202fc24b83cf00ca019c00a8cd7086640ac0b9c23919c5011e1e7806501a202fc0338491008e335a06ec1e3012a001c0208043024a034405f806500c6009c00b80dd153a06540b98491002a2ba41d081a1099206d20b9c043000e019403180dd153a06540f18095024a034405f812f0342125c574412f8ada06d206ec063000e019404a826f008221d400a8ae906260b14379869515be018c032806715ba02d61198ada812b001c0208043012a02d41e4803b0b6216942db85b90b1a019406880bf0e0e11b44908cb71a022f34072815f037e411c10340b5812a001c13780410ef62484241409580ca018c003826f0082005404a8ae9058a1bcc38b8041000e0fac00a40958082001c00a82e500ca09bc1e783d51a321bcc003804107aa01941e78d1904de025434a8ce2812b001c0328041079e019c11c8cd6808f08d4665401580ca1ca41e483cf19f9001e0208069000e037400a83c9079e011c05a812f126216a448181c9012904be05a800704de010400a83c9079e0f5406e80471df61bcc0338e47037608e404a8e8d1df2245c2d0812e816b001c1378041002a0f241e783d501ba011c77d86f30086055401d8503024a147c45184a31036135c3f582250169011e0038be101a202fc0238496826315a426b4047808600540aa804107aa0f2406e800704de019c2c685a5008e06ec07280951c9608e42b940958b1a010c00a815500820f541e480070a06041c0928451012a2c643ad851d10ba1e9c437857b09721baa023c0671afa36bc2d182391b15) (ReplayFast.packedGroup 6 0x22c816494b8c86252a2a1c4ab0a851c76343871c8be31a1c2f84acd8ba22b3253ec5590fd91dce01884b10ee629f429d4adf84be010c1428add81ea02a2319c6750c652b6e33a882a95b31c2c5684ad583fe170a20bc67b082d2b4632f886490631b4c1a2833b10611b5634285d90cd5181e36a860690f721ec27b4acf855a08a410982d8959b1c2c3174acb855a094217fc6c10c5e3e5417f4ac9803a414a17fc2ad05fe08a2563c2ad05ee094248bcf2b05920b62395c469122d11b61ff846c8c7b0d14367863d126e1cac7fa4ac188d211843af4937844624da39ac735158208e411a8dee9583376411f8e2c957f016c02e806115c923fe2ba88fe957b156c2b3818495772c642b1851900aa134255cc34505860c8255bc6870bf12ace2b584d6923302341558918956306540c78bd8955f06f40768748820316fc08085c2955b1b1c2ab87ec95072a0c5d84a899b1a1a72543c01f1ead2a165e18c5103223172541cc490322315231cca830c7124c649886a8950718f4323864d150518e65448a870c722a12544c6350c862a22324c649150d2aae01e80728c8319040b1815919dd2a9e553816302b23392553caab15bd2506553816312812aae0ad8b52954f2c9c0ad8ada85fb08bc11582fd1f29085e10b8264954b1a143fb40bb83ae0cac05d49358376056449a4aa38422184c1154aa186a2030c2494a9f8c1a1b0254ec7070852040c2494a8f8cf219d44f34a8d818203542494a6f803629ba545c2c3064529f60ec818294df00c41d14a318376286480281469433054c5db4a0f81fa01f23bac9b90aea26da2c8c5910ee91c2e10882a70451174e34085d28d230ffc3b945778d2215dc3854711855e08ba2bfc57f0e2214ea366c6cd1e75282e2ed83bd0c5527160f7850093871184202499b8d7e1ae427d46378d1e18dc6084999880614ea4c7c33b0fd9257e361833b0ab216ba4aec3110ef916b60f3833b0b59254e3418f3e929307340c149478c323d2a03ac0fd00c6077c03a494588960dbc1d94491823212424a1c1c9029d174e2e9866a833315740cc494182b2333249dc5d912550fce33b83f28fcb33c43f28b6292730d042dd443b8aa210ea086c10d020e12f249bc2c305d924d60728e0e92670f2477d49319cea1b9a497c15502a62c52414c341105123be00388ee860f0c4418347638c9a0ad433c876292571a1451848fd8ac223f218dc0a5063510ce38a843292531a1c63c44bb8d0612ea484c55b121121e62b088788e7b01747da45c1837a1cf221cc05d128110de21c8705086d14961ed803f00e5000e0ac8525079e3dac401801100061702493c08311d91ce63628738924b0af415d80d89243152c3d0491f80aa3de409f491d80aa0e8248cc1011fc91dae2a6849d025212f43b58172922f0a9476d4913990e2d840aa8cee8e5b1cb437545e98aea3e2a04dc09b0bd1244602980550359243e044808f08790f1e25f8b79078e2e820b8c6b70d72048a070c0e102e120b62b0882c90fb07fc30f482d90fa15041b581d901b11b7e416854f0aaa28ea282c6df0a0921161ce8844921b07347cc4381895a0e02412c6e11049242e70c8ba1046a39a2484c57d1a9d241e1ca84a709ad07b636e81ec920b3e640d848c7811e231a481c5711a9d23f6099817f036521e60bf887891e70a7c13248e58682410a46dcde105b9235616382da91a7075c7cc48c786ee00d2285c8c71442142c51648c78a0e231a466cfdb00121ea2407c345143911f62a3847c8dbf203c28886de8a4f1e6440485270645227623283c08a7b1b0c44e43c7878e2e120bdc17b0a791b7e4fc89fd0a0e2812167c6df059e1b02465c375114d231e2888a1c86170c2c08e86c0911f223c76648c5879a0f9c5ad48c38dc207b245fc1330069229e16482cb006921161ca8844859f0b3c45348b385ea1b02456c0d5078122ae255887c914f0b4401a48a39d122dc411c8e42913f227c4ba8515148d227e287850712f1211e3658846908b04ec44948179c7237dc11a8b608ff7205c3fd884514f9224e24a82dd059200d2447ced10e123ab2445c13b05bd22165b28e83047238f2441c0a5013914162828a0e8833018420c4115822a045c360487f95c20b9c5ab487790ee388c11e8b4a863715b418d4207840e29a431e8a6c90fb158429d487b823613f243cc4b30a7921de11d8245166121d6342825f014a0a122dbc5b711fd21ce1a68f8c82f305e4199486f8d0a21b62b387f68507026c15e828290d70d4c021486990d2142c287895c90d3278428b895e90cb1b7431344f789fa422c27b4861800e226242ec38d10b912062be848090bf0c5c1b2485d8716290a246c38d071628e2245c48d0916036242cc6dd0d8204262ed81088663060419848578722135a39fc49d102620443ed8f2d0e7e14ba2ddc6cb0b75214e2818c828b4f0a2c2d3484b871a0e2c52047fd90961ff23efc7450fbe15ea428c15519c9213e1118e668c0f088c30342f180be0bc4459458b89f613f4232858a909b0abc12848498ae2235a423cf311f0921162898a4e900b20142cc47ff8a2a1ffa412c4ad0d811ffe23d864d056a0e1a3eec5750a9e1b2c28387ff0fba20dc4128f8f02ce0d0418748058fd62012055c0ab1087014c0d9483f8e020da241ec46b0ae2166241dc5d10be902ae0d781b301e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc144810503ba11a45e283f706a20d6417082d1175a0d4c331859506160c145188ba887ef0a6c5e48463177e119c5de836f08d22f141498bb305322ee405c810506320cac5d58529038a1da43df83f68caf0a6c5e481dd08ba2c6a108c215042200cc1e0845f0ce117fe2248453089e2f045de8bbf011e202a244c1c702b2122424c872f0ea2406224cc0e900e60f3c1f383e5177a2f1c5e180411659122601e8bae890b2ee40de835b175910e62be8f98881316f4290857a868f17ec2ff8fbd178d0c56081807c852f0a947f2425589222ed20e5c0e502c601ca008c0110396066e5ad8bb880230f3c074845300c20a5c04287450e923dac3da819b04aa18045d8841b05c22e645d4801112850956042829708a6018407487490f6a39020cdc06101d21d243da83cf0bf60eda0b7c2a1057e099c34680410756118418a8bbf205e1eb47e787af0812185c21c8bb3052e126428d825506320d1c0b78bb91756066c17f44398542099c2308bbf205e1eb47e7840904f62b02204cf0904562ecc102829704a50c562fd840917620a8420d82bf162e1a2432b8315176d10262fd86011b262f22120c439076501e6120801f09122f1c7a3801f00f22ed414580b5175a03ac1bc8bbf010e0dd45dd8bc1086e102422184e11786165c1eb848511be1f1c3d481bb09e62ea2244c24106f20dd45dd8489178210dc20483d912e5122612080fd150d090623280b5175a227427084f317862ea45bd8bb10c4218645e48bc7097a1a7c24482411781122622484888d3f0774144829117c109065e384bd03ba03f481e8240891306ec02e80e90b2e1a7c1f187c909112f865ba8bb497bf1c8c1724bdd89c22f0a573c299001503a607480ed15cd2aae0428087176619945df41dd83ba2aac54d41dd83ba2f6e5d88bd9846a2eba5e9c5d90cca189a073c0eb01ce2b9e5d680b51535171e5a38bb8898b186411541dd95562a6c0ee84c50b8e2f22555c0c100f90e865e38077048107760698a9b03ba08bc5d78ae707422ea20eecb51178e184c5e481dd175e0e8654d8bb7047e2ed41ad835307422eb22e3cbaf048608fc5e38bd917691316262815903bb2ea40ed8bb903ba2cca262cbad03a22ee40e98b3287432d445e38a9b01ca2ee40db80d50182034c02d8bd305c208a4385822f176e2ebc00e8033042a084c5d985fb0c32185c309823f0d822ef45e48bb508a62dac2e3873117762aac1e983cf17862f0426283a106ba0afc79c849697a72d445e38a9b01ca2ee40698baf047e2ed45ec8bc9053a2f4c5de861904563c245d984f1010a2f1422a85aa97b3030430990671e1230525e9c1b7053a114c21c85ab010a00345d983b90bf63c225e8ca9b179f09145da4b5196a22a6a5e6c2e104512f2e5e08103047e2ed25cecf5715352e66150822f15ce2eba5a8c243175d042e3848bc8801f2ec45d7823316a1002e0e3805d05ce00247e18fb30ef2003c11340098012002c0854b9185120a841518bb11772082c17382270eae216a5c6cbc901ae030c224845308aa2f045de8bc5077a17641d4857d092d2e2e1218bc69703040c5e08445088e2e045de4b8782b205445d44b8189e62f125bfc245178d2dee5d78233119b01dc5da47c98f921f1c7dc88cc804b186401283c096eb018c07d80d896db2eac18c818296d7021414a8fc296370a341498bb520822eca573c23515472edc17d8bb08f7b2edc17d8ba885d72da407681e306de0184221808700ee2ed41458ae70f7a1f247e181bd037e06ec0dc8bb9178a2ea45d582eb163613945e142eb88861a845e483f70a42193c30f82ea85170a24145828d05222ecc5d88aa317912da61e18b61809e2eea5aec21118292d6e1a98bb684832ebc1208bb480eb114403a8bc496a32ed45a6c35b176d2d2e17d8bb6968f0bdc5db449184662eba03ac44b088a2efc5e0808f00e904be0f181bb03722ea45d5812f09212cde59b8bb6968b2a6c5a1c23f175d2cde59b8bad20f204645d581c306aa2ee259bc1b903de2eaa59ac4f316671c245e2489f8c020db422983b88c1f413c28046098c1e18223fdc7fb103f227c40f85170a222622597c245047e3862596c4e709ba1b02278c4ed09e23e52592cd97160e057465a4421884240aa0bdc56102f52c862b684348813102464d840d178110262078409177d2c7658e8ddd051e377a58ec28b052a379258dc4450b2e0f2c24440e3881e038a58bcf0905092c4e6e88439002300441d94b0f961e37e471e823516c92c3e587823d046e2c72587cdcb04862cc2442c33503ae0cba43bc87711092c3611b823d165922c64588b0b95ee2be66b3823d160122c666088b11b0d2bde121823716052ba624e8b370a592a1608f81828e6b1cd457b8ae9150a1cd457b8ae916352bde39a8241048608dc5974a8584762c5a49ec3cf07862df2487c5750a0212ac47448c989461d2a2cfc47b0b3d12f646484bc8db71a1c48744bd95ee24f436d4129893a04a425e42c5858a2a12487c569072e243a302c67b0c0924f6326893c95ef191c36d43258d0a0c92578c68b1e7d24fe35c86bd0c4911be31883d508dd1b6e36d893e95af2b5c6234aef97d234740c98c528db718c436d8aae95d308f412282431b9124fe464893e95cf3f044a24ae583262faa557cae30191252e3da8aae927f252c49f4ae3811a) (q (ReplayFast.packedGroup 6 0x2ee2009c491176a0a94171800f1752072405981051ba23ecc0918a18800b02dc5dc806d176a004c0028bb100022ef403a80b7177200a40368bb50026008c0ee800f02ce00c400d811b05c20d4416a81188237020c0078ba9038201b45da80e7023502de036811d176901b60368bc9001e2ea40418001177a02cc011802903ba0a9417180b701b22dd407f810315362eb45e08159088a23b205bc06d1792003c5d481c1010600045de805d01661104231845d0e922efc5e087b506de02dc1d9407580ea0ba208ec01301ce00145d8800f1752208c0008bbd004600a40ee8441088a03645e080fd05d1004e073806d179200145d8800f02ce05c45d481c100022ef408281dd05620aac5dc8bb305ce0c74009811d02ee11442228521178a2f047e384af1fbd01b60028bb104aa01b40008bbd000a2ec4300800f17520a7c5c88bb280db00045de8005176218040078ba900da039c01d814b176901b60028bb104aa003c5d48005176201b40a5cbb702470b9c1a98bb880db00040a58bbc807700045de800f17520414011802903ba036c07480d91782116c22b8bc50a3a2efa002c02f000a01b4073803b176901b60b38005024600bc036811c824700045de800f005e114c5e482af04620b4408cc4af024500160178005055a2d1c1144005801e059c0b8802f000a03a40738bc1176a3cac18a82d106122a6c1ad80e5175900165dc8005178e1834309811900022ef45e4814b88a604760078ba90106070408dc10501663eca08cc001177a2f24229800f17520704041805d01660414018802f05c2046c5da80e704521c2c80780d717663ebc18e81770a420ea2002c16700022ef40078023005207743188005055e04642208445051a036208cc00f0002059c3188005055e0b8c5d481c10106017405987451ed6046442d400582e224fc31286bb024500060078ba9000200145d88bb705ce2ee408e83531769047684482e8800b422454d800500020b8401786191e562f3c5e34073801e2ea4011802903ba01ca002c031000a0f02039cf6302062ee481e82e71761001600082e1001e2ea40598105003600bc06b80c50882119422f845904622f145df8bc11762072404380e905ce2ee45db8dd11eae0d5454d8159175900060078ba901660414000844108ca117c22c8bc5177e2f040e4808701d23eca000c01b000a2f040008f47153500060008bb500620f0411c8bb10c322dfa000c005178200c41e0802300520774000810310160a5c3a18b8c800b00c41e085fb001e2ea405980e9048a2f142708bc300f22a6c12b814b1cc20f945da87591ed604743918733176201cc002822680f302d403c815b1759095e1228bc509c2003c0a58f6b1cc21ccc1058e5a848b03a401883c10bf612bc0078ba9016604140e484471f66020c0048bab1762047c14d420b81ce14941228bbb128e2f1a08ec02f03ba0004150811c8297003c5d4810509c239840a54001801e2ea4082803100020a84151829f17622ee45d983c10bf61fa40a3c75705c900060078ba90166041401880230052077406c880b16ea036c07f8bc115362eb40ac81bb028e1cf47b5808300021ccc5d58073023e04841f38615178d04762ff8bc90c4208aa08dc2a1023300bc5e640b99f6601b6170822c80271d9c3d28720801f004c0078bc9055e2ec400d80c3054a2ed411c8b9c801f02e400981191756020c08e811b01660dc45da82a11762082c0368077153608f45e3800f0c162ef2007cbb100be114c80780e5001e2eb2036c20b00260dc45da82a11762017c08c8bab05462ee414f8bb3063a046c19b80b9010602cc182900f04ae2ef43008077153601b44b8425780260dc45da811905462ee408d8f771665082e08c8bab00260dc45da82a317720a7c5d9831d05422ec410580b31f9e095a1b8c49117620dc454d802f023604741228bc7176e0bec1168617153d0dc600980c31aad02e600980d702322eac01180290372070c5d68bb9016a12d415688d91535004e0098bb901722ec4195c49116b62ed2009c0b91762017c08c8bab010602cc0e1801305c60cac220846708d2118c3a48bbd178a2efc3df8529104d0cae00980b91762047408d8029065618245e3823b83ba08ec11e8bb516ea2a6a195c69d00250c2e5da82e984722a6a171c0230052077406d80e901b211745e04013804600a40ee8bc90026036c07480d91782116c5994013979204645d581c301722ec402f808301662a4418583050e8e3f0c3918fc1166a2ef4300889f09720ee45dd801306e60dc411382e905c6013c5db871f153620441e983d500e21b945e18bc70de62672185c6dd023a046c2ec86c0860b046c08c845508a62f147bb8bbc81732d2c05c429b8c3a188c360428d9782040c07e8bd0838b00bc11540b3816607142e382d1053a0a545e48bb30cc6230a0e2c0b3051202e60178228816f0f3c5b48a9a81672ec41498bb305322ee4182832b006200a4011801b05aa0a6c5e4802f0cc602cc5e284af0bfa13d409140b397620a4c5d9829b179219945df829917720c141958bab06320a345da80290166008c25a8bad0cae2f0405c80b7020a165429481c50ed21e9c2bd430597620a345da81dd00520a2405982991772008c06c8293176600bc15e8ce08167008c5d8865717820a4c5d9828d176a0a645dc829b1792) (ReplayFast.packedGroup 6 0x2edc1a98bb9090a0b9c5b5877905c9003e5de800f00ee40e4382800d178e2c5c3098bc9002202cc5e04011801a2f1c0048a9b02de2f140088bb30e162d3405ac0e71759003e06b82bf00122a6c03c827b17662ebc11a8bb1176e0d6c1a98bad1772003c5ae8f2a80f340ac5db4025804a01de5d8802b801200aa012c5fb001a2f1c1508f09057e0a143448658801b00245a8400b85223f0a004c3a100122f240058bbd01ba007c03d400b80122f2403b8bb50516283c5e080e9016a2eb40978ba903760174222800b1786003450c804f17762ebc0128fc31f82046c0918347176100960428bb304662ec43098f08801b02d45d6812f1752283c5e080e900ee2ed41458445037600345b48b12801b01dc5da828b025e2ea45078bc1088a02d45d681bb01d200345b48240801711140dd815b0796002c0068b12801301dc5da8009177a283c5e0811d0161002e0ad83cb028d00265078bc108921a3403b8bb5051603a405a8bad025e2ea40dd8bb7004a2ec403c8085010e020c5d98bbf175634d42fd800900162ee4170878e80f304bc5d4814b178a01e45ee414b941e2f040748449025e2ea402e8077176a0a2c05a8bad03761d243d386a10b2a121c203814b08122efa0a5ca0f1782013c74740258c3200941f5821106fa2094116412f825e283c5e0412f816a2eb400081dd029606fc0de81b9178a2ee45d584f309ea2ef41758bbf08c204bc29c84051f320ca41bf414b919a00040ee814b177a2edc03e815100f6031427782f5003e18520a5cb61088a0a2c05a8bad01d20f0c1b6814d09ca2f142ca814a829b0db41e180b5175a111414580e91786165c0a5cbb700c202d45d6800103ba05447d282e117720ecc3d88fc10eee1e8c7e181f10696020c0c68b6c828f06ec1204123888a0f0c811411d888a01dc03e807b02362ed4061801d0f660a44350822b0ff217ec34b411b888a01f4027807b01862eec00e83c306da08ac2fd83b482332ebc08c846717160844262411981fa077437b40b983ba119405c82a101fa1bda05cc4e108ca2ed427984f117523984105872f0ea208b411582e1055a05340e38bb8801f2edc5a18bb5052a021408580e505c20bec05c8ba9178216ac08182a103ba11042ff903d001e2f22085c1590f7903f607e841a820b422c5e240fd81fe2eb40818bc101cf2edc05cc2e105f60bdc1798ba909122ee205bc03d03962eb411f80ff176902ce08185d901ae115c15f875f04f619c2039c15109be13ac459402980e603f454d8029176a2f1c22e8e5b0186184c34e407380522ed45e3845d03ba02c4036c2af0c261bda01dc37501b900a65e380290c262ec418a802b97b22a6a014c45d1ea9008e2498565092d004e3428286800b2a6c002806717b5001600781dd000a0a947e4400f800200ac00c802d011e12f45df8bc708962ef43088862800b2d145da400183ba00a4011803100022ef40028bab001e11042298451089611145e48bc5177e2f0429c8405012e122c15782a517622ed450782e8801f00145d5800f175202cc0828023005207740098bc500e601b45e48aab08d2036401d8bc11c9e418407e8bad176a2a6c0ac83ec807701b45e480b71762004c5e28023005200ec5d680b50e560c2a01dc07300262f1401d8001177a003c5d4801b00060462036c013178a01cc01d8005175600045de800f1752006c01180b9176a41845e0806d175a000c7ba8a9a80db01cc0098bc501722ed40078ba9016e2ec401d80b300022ef4300800b00d902e605b80b189222ec2039c0b7176200045de800f175202cc03980b9179218040058bb905460952039c0d7016e2ec40098bc500022ef40078ba9020a02c407480e717822ed403982a5053e053c5e48bb30eb218045ef40b9816e2ec40078ba90166041415882ab17722ecc0e382e7209502de08d8bad016a2a6c05c85fb001e2ea402e80b705422ed407380b3054e2ecc04282ad1772071c7e18fc1000a2eac090811f00022ef41db86dd07aa042a08dc0b7054e2ecc04280b305422ed4073800f175201741568bb9038e3f0c7dc81050036200c08cc07b153502e605b82a71766021405982a1176a039c0078ba9055a2ee40e38105005e02e205bc0b700022ef40078ba9020a00bc08c8a9b079e07142fd83b70f623dac11482e10fd2171a08cc00517560484018801b004600a4017822904560b3c30683a082171b043068bc6816f004c5e2803b001e2ea4011802903ba2f043c1845b175a03640dd80fd153605640098bc5000a2eac0008bbd001e2ea405981051ba2106404383c9177e2eec29c8f448077008c01481dd01b603a406c845b1781004e0178013176202dc1568bcd00262ec405b82ad001e2ea40e48001177a00145d58121023e02cc082802f12861d6c3da803b1f660214043800d17662efc1dc85fb0462199c18186c0807700bc01d40b780262ec401780b70216039c5da82a1007700ec2fd822a82172ee4082800f175202dc0e480b31f662aac08540b780262ec4170800f000215c40028bab024200bc250822c8027003c5d4801305ce0cac5dc401389222ed40008bbd00262f2430080b7001e2ea40e480b3020a00ec0048fb2816f003c5d48105053e0a8c5d98bb905ce051c4a1401389222ed40078ba9039202cc08282a505c62aac7d9801305ce01d65d6806d86b2))) (q (q (ReplayFast.packedGroup 6 0x13ea1b8c6390caa3b4a157c5df080619c20d6c229055e19aa0c5c18b03590db60d681b50ac2234a066ca85023e03342af82eb114d062e433818a8697040c24b43478d721af4313433f87fe000a19bc65d075d061e0f385090ed504860c481870c9e048401880d507821402191c7990fb60c8c3588f34865b1534528432b913a248a0c9c0830a5211343ef40e18326038218acf4906290c76205831c8653128c6ac431d8886026218ac4a31e9e356217dc51905f62c62189cc5f125e3302184c4ab061214ea185d0571f3611c2184c4ab1a9e0c7c27c4305921215f44a485c48607139418f8d4e85f724242be86ec85f318fc3258a23067626ea17bc1830a81047e08f818884af19ec12b41298a9204a217ac451076d0bce2a48ae885e30f3449e42eb87f61dca0e1c55b0afd03860e180e0847b040c11e424f8e2a093a174c68b1f0509e613c859285cb15a442b42e38dba282a0d3c55d0fe503ce0d380f282b7067c0ad42e18d0220ca0eac4a31575062e0ea818a85ab017417842d18aa6104a075c0eb0b810b3e33c87fe8563157c3fa42a786ea0dec26b429b80a60ddc21283a285331adc18942978b3214b423583f116410a562a8859e85270cfc3a3428d868a1982145c68b065a1bd416a4275884e40aa139cdc10de63652096c677025909ae73c86e684d3159c7c042578aaa1ca212ac6c30b5d093e2b38ad4848b0cf433c87a084870b0c7c341018202124c2df42419b3a33cc0ac8b66847b117424b417b905a100406c858902f5024e19e80930ab21e3413b423b8d8a1b1c52442378cde19a4155869c84631ff4351422b89fa044427b422785460afc0608d9e844b35ec66781591661084e3408d3c84230b0c404420b88f6277a0f8c5cb0d56229433541dd80561aec34841cd846a090c72641cb9b9637c41738cc4838b212c526838914e10706389885e8377184c38841b980d2232a0c1c1830312076429d402f803a00bc09f419b88ae10120b1c67502c5045e08b86b2830b160c180817788b213fa0b8c6851a8505be57d807682c70cec5f8817282c3044c0c2415d97ea10346d7415b822607340c240f381e602a602880a8816b1c1405a8cf505b9053e45386c0829b1a0c47b414b8a0e20aa0a3c63f208504c60988147160a08d46bc4147847e08cc58141319ad62c0411c8d66825f2bec2fa412d88f61a8a091c67712bd047608e8e6d1c3a08d45d3411d961a2d041218dda8233046408e8af90246165445441239bae08f4594411d95ee090c11b811b967a165459c4119823235dc70d85951c2d046608c811b046a361c2ca8e6a82372c542ca8ba482332204733410b826e32ba082cf970be9009e1c6802681fb0e6409840e98aae26da004c009182e30041348c0c81cf244c0738c3702c22b82073c15d02ae2b0a05ccb9f17461c245b740b78c822c9205ac395073a133c44940b3859604cc16e40b1867a19fc20a4079867a19fc049855904e901de34485f680eb39a41738d1a80db1ae454c403d8d0a1b54140868d049d00ae1ff9016805304f416e4025806a3c941c88ab280231c0c3808435087a03dc053400f8d16220a006c2b11dbd002e075800a80130024739826d1bdd0026139826b1bc5001638181b480071a0c3af4001801200040018bbd001a031406180bd03ba040c2ff8bc1179200145d8823b178e18447aa40098002002412a8bb0801300340048a9b175e2f2c002c003177a002454d844708922f145e486210171000e004844508a611445e08bc9000a2f12000c00f00562ec45a380011752003406d80c300122a6c1178baf047e090c5da8bc7020603fc30c8bc1175a000c5de400f80122a6c5ed800f176a00445dc800915362ebc01e800d00022ea407f8bad02b2040c5e081c701b6016c795870b04262ecc5b58731093100460068009153600ac5d88baf1796002454d801116862ed2008c00d00122a6c07f80b48003003406d80091536016c00081dd0022040c07f8bc1175a00943d5806d00522e1c0b1810b176e2f0c5d882f909d22ee45de81bd05320f3c1e24029805201da036c00d17020042014cb4b002200340048a9b00da2ec407e86dd005101b6006801101fe2eb40368bbd09e62f140df81031782111c2748bc30b2e002454d83e5044a009406d805b13fa23c411087a880db00943d5800d002203fc5d681031782036c0048a9b00020f3c22284b9128a2f245df866517660a4c20c81bf020900a601287ab001a00440818bc10186002454d80fd0bf609442778bbd17023902012c00d0022002454d802b176203f436e80251786137c7ca8f2b00562a8a012c00d00122a6c008872f02062f041f280b7175d00465da80b1000207745a58150801b0034007c009168900360048a9b176a00345e3800f00562ec415086190231003e012800d177a003c00880291792124c011806d080e114c0048a9b00f210742148bbf17760f241fa87bb076901b61b7836d177e04b45dd40418926008c24b868b0fed00460078bbd004a07745e080b3177e00445d9808d0e8640f45d880651752002454d80410a360a640cd40418376071c03a4011977a00940048a9b178202cc5df902f0f661c8c0208bb105260b94008851b05c22cdc5d44041849602cc007800d178e0774020806d0ce102ce00781dd011e40f403b4011888a002454d80e900b6) (ReplayFast.packedGroup 6 0x5540a2852b04920d0c38d8579056e3f0a14cc56d053113f63fb89e489eb287450f82570bd2286c51086830e2a3cfa279c7db0f9e1bf437d89f913de27ec26f8cbb06721274562856d0706276c092829889e3288c4ff8a53068a0ce42f489e710de296a26cc6f114a503a607484d91369090e11d8a4f14ce29b45028a2914b227040748675048513be50184a909d719d429e44e593f215244fd4403902a204c11d81310fda100c5228921146d137e4fc8a03070e27da20bc417151e299226cc5570a9a291226bc6990d3603621c6c131047625d44bf897b130225cc201838c899729544f1821b0e490e864cf89bd0742086c36644c593fa151c4fd44bd894611b225cca670dde296a25ac54d0ab228e2259c54b136512c64d0855313f912be4d58553144112a64d0854d13f5129e4d5854d143d106e20d85590aa628ea20dc9b90aa226ca098c131083628f2250c1b500a636e224dc1fb01e6086426544998ad6335426984a900c912460ac82351ad9122e053867082bb2c2c0ae406580ca06ca1f6c56b19aa134c26c84a9094e0e8c1f6805300c9122668288d30361121e1638a98890b04ec46a417f8d220ffc341817f014e0aaa1f6c3ed074511d652e854714a90ec645681f283b7076c2804245848a28a20fbc0c701a603540eb81d1076207dc2178af488e300bc16e416182c232ba20fc9c1137e26cc1c3862c815b03d4056408b937a107c4cf4007800e022a0bdc00702f50a2e003828a825f001c097416f800e05ba08bc007022d07de00381f68213001c084446d800e216205ac0070169053e003814e88d3001c7dd400d800e0032012c0070049119e0038afa88cb001c48c4461800e2492229c007118d113e0038872889b001c453444b800e2112224c0070915110e0038892887f001c38e42a9800e0aa221dc0071c4d10c6003906081b3001c06c4035800e00d2213c0071e490f0e521867b019e159c11d84270e320494281861f0b92024423583c2884f08ec52180cf0c091076053892a883719ec33a8a408833123c1cf82f594da290c06782f514c1105e33e867513d50e361c3838c880715242aa8a3887f3155c2aa89b2876f1a0c1ff855f0eca3dea1d8c00701aa2a340fb43ad814a157c40986a51976126c1c1853b09060fe41a58286871b1e8441587f10d561b3c01389f6870f18fc37e838d05a61aac356873707610cd63458d4285eb11ec77b42d384ae1672167c5a314b50a66052831b03660fc43a940e98a9203a2126c16d0252316c5454245944618fc51341e986720cec4f68af113810796501863f140906062a4862c826319dc33d8a64825b0b4c131832e8177302c23686bb0175046e0038181195e2ff409b83348177157c1ff802b017614fa068c65d0be5033e527885d14cd02fe00383b7133200d2053c007075901a61f8841080cb24340da403987221e52005c007026e22fa003c00b062e002c0258007001600e42b888ef00d2019436c890e80cf1a2412640638cea2ab202cc6871e6d005e38a8fcc80171b443ea8007053222d400585730a1e3c9c40988150f9e005c477871511f201642c385670835016638a850f0d8604a42ab88e90ab6091438386851131005e3ea800b0ae6143c0038299116a16342a7851f1e4e206c3f5806500c639642b8859b03c604c4320400b8faa001c20e88ef0016218420c851501a2033c05f801711f2125c15f8417059e0ad44708569072e10fc053813b03d2100a005c7d5000e0a6445a841d11de11d440d87eb0a2a210406880bf00ce23e424b800b11c20e5c24185871f2615c460189288017193423a881b0fd620643938515000e01a40318059087604b433b847b052a15c422a838703ca046c005823904463f0417a8b8280cf001c20e868511de034405f88f9092e197c0338063161e1cd4450835d08f6420c470441d8e2a158c20dc7070d0a10663408417819e02fc15f806700c60c1e32f873485331f5414c806900ca128c37084fd193a140c2b8893900ca019c183429980ce01942b983070a1e0d0414c85ba882b15c412744138cee0e1a204cb0716c616545af42998ae20c4414c4131881204c208dc06700c6104c0ac811a8827019c0328cdb0b2a335a206c125195d0d0e161822106860bb2205c5670e2a2a521fbc13f05b904c6033806500c604c455383f712811026032806306b60d4c44488bd15d60b9c5b7440380ca018c5a9885118fd0fde033806307ed0cc61638330853301a40338065053232720b4c13b02d22aca1fdc14d0d76302a1fbc23307eb08fc59d43358d7e0edc131833487db015442143eb814a15b429085710dfa14b429783f102ce40fc007420f841e2e6c4998f0e87a71af435c86bf0c56213449f42f186720cec4cf42ab8cd219bc1558216841f083c1788b88879b0f3450d847b144d0f3623b847f145508c61a2823087970f2c56b418f9b5e357c0c78c908117022c2d843cb95de06540c78bd683430f2c32381a10ca229921e5c3cb0c9229b21e5c64303410f162248455089e3c62043c081010e2f920aec15d1b790f0e2aa838d082d0ede25984b100690ed6218878880870acc021425d8d0a178412e866a8767030406a849687533dec41e8c0a874318d432389d686570cac7af41bf837e0724660438980ba017c66e437f8ab215544da437b947a15644dd43738956)) (q (ReplayFast.packedGroup 6 0x217452183f1016227b2031ca4f0cea1b4c1a280bf0f3e158403140bf90721bfc38685b50aaa1a34535833f1485018e1a286d31fce059c031854f12122982031c67512063f4a015c1a1017e02dc067823b0056140c36580e700c629244fc8a4d068a19d4080879f10721bfc38685b506fe1a34525833f146d04064da8fe71572059c125810106fe077451b41019572092c7f38167068a29347e98831100e15c4346868f0f86292c2ec867103ba1b54200866b07e228dc4f087010e0a0b440808a4680c7033c05f80b70056039c281823b029a055c0c080630ce506061a286cb0cea06043cf88390dfe1c342da83f90aae1a3419f89bc8303141c7f381670302155c12a4181921226e20abc50300c614120a6c503019e018c16740e78a06142c031c55b121215f40ba8309063e0de427f402b8476039c37588130f32053403189f9149a26d455c8675051a263c1258a4b06fe17640158a3680c71bac40987990d960b4c0318fe71572059c125815703ba29020abc3451f3a1a3437588130cea0a3429e8aad137a0cfc1fc414d8f3229244ff89bb1fce2ae455681670496077409840639406018c4d040e79446287451389ab0cea155c29e40bf8342033c07380bf019e02dc0a68157149a280c36586eb05a6204c52087991fce2ae40b3824b03b9055e2b086eb102620443cc8f2d02ae06044fc41578dd6204479688130f3219d429e86cb0ac20b4c2a7815703030d147f38f8b02ce240a0abc9fd199227da0a6ca4914ca27fc1218345051a19e47ce8a630a7a1a342aa85d9029a28f2074ca01067e27da05fc0b7019e288c50e8a27048a06044f786d30cea20ac169854f1436332451040b7816e02fc514833b138102fe05b8211016e043406780bf06760ce44da89bf137607241a286d30dd60a341698f9d0e5a204c4d9868d0ae21e642af8248817f1bf437d8a23143a289c4d581a5070e0cf43758a1b13ba204c40d82e919761fac38a838302ad02de06780bf1452039c0d080b681cf1fec281857d049d02de19c89ed140a0d142b08aa501d2260428f8419014a23f4052868b0ac20ffc25d800f06160ecc0a8907301ce067c05b40e98cbe147c775841906ae07a205fc1a1019e087c05f8503041a0d140a287fa817f0ce42b086eb10261e6412180e911ce27e452689e105860d141468f9d0e5a02fc52540e98dd6204c36583390dfa1bec1698cbb070603a41a2872d0ae2095c4f58a4115e21a2c38a83ad14bd095e1a2872d0ae23e7434686eb10261b2c169879906721584146824987f60d1416189df147e1b54125870f064d03a626f80e913b5090e37588130f32158447a8a6513fe279c1618345051a3e743968a63017f1a342b886d504ba21e412580bf064e028409b86a6843f288c50e818113de1b3c37e86fb0dd60b4c409881b143632ec3f583831992055e51081558dfa3dec1d483b70d7611740a641299f3a1984346833f144903a605284ba819f033c0748a05145227041a2833b048503a60d08129019e03a411d815502ae087c1248257149a29144da867502da2d3a12bc50f12fe0d140748675101a1e5c545897702da0b32124ca490a1e25ea10fc0cf025208340aa41579446289c33a825482ab03a411d81550d9e0874161882b0dd60d1440987991516136433a8a4d02ae295a10eca2315b6289a094c0cf0252084612282f9067626fa094c0cf0252069419d89b50393143c16641a5943a060628789688253033c08686cf02520d14178833b0e5a26d44dd877505a61c5479c89b28253033c08686cf0dca204c3e78a1d1356287c0948968821b27bc19d89a0819f068411d80cf021a293c5338a6d140a28a452c86d30cea0b0c1a2849d0a9220347e9871f1e5a1e5c2ba85cb0e1a0c84530868d049607fc38a866b0d060f0a086c0cf021a140c3fd824f0ae2083410888d682af06043964155940627fc27284ea821b08ec08686cf0dca05540ab83450d9e1b94409879904762a2c0d28a4d148a14ac291862c834b0b0c36786e510261e64190824b04763044295868d0806060452b863714aa17646fa41818dca204c3e781a50a92149c2f1825482af28745138181143d055640987db0f9e29245298549093a2b140d2853d080604941c18299082d043611d8a0313fe139431640cf8dfa04345278a67140a28a452c86d3068a0ce4161849d13da072441a88370f9e1f6c067879305de05541f5885d0982055c4c041c98bd221bc53040cf949e127453386fd0df61f3c3ed8cbb158a0e0c0678125053104367fa88131022206c79687eb09e204340e4820d04234134287880e841b27e42878964839313cc1a287db0dfa1bec50e8a1f1976095c24e8383143615b434187f7144215d414b410d821a21240aac503049e1fea0a2c41511ad04367fa88111e5a13c43c888130f9e1bf437d84f30d9e13d419c82c305aa2074176821d0cbe051452289e311d632ec086852b126e0d0c10f904307060e3c1c2848d0392295434684551f5a15b43458483063618a406d87f708be125a0a2c3391fea2044796814513c217a44378a46828b08ec7fa881310221b3c3c882c305da207416a83390f9e1bf437d8cbb04ae043424e8ac507060e3c1c28211041a04942f28155028a07120aac8111e5a204c3ed856d053217a434184fc828b1b3c7fa88110f2220643bf838d11c6) (ReplayFast.packedGroup 6 0x43602186fb0d9618cc498868f08d60432083c6fb0d9623442b381ff0e2a041c03482b30c6624c4347846b0b92140c074810d8dfa1bec52581010d2a32ea083c8d106820d3c1a688d70b6a05142b8850308661124074810194960e1c51f40e78342039a074c68504be24ec14186990d36113c0bc80d881cf3fd4409801501ce03a420b82550202121c4dd837b0a9a154c5298cc914b5040600a8a49155a153c2a489bb14b6120452940e7802a0b1c7fa8a650202292407389e7067a2a644dd41018dfa3fd44ff80150202279c19e89bb021a15c4083410d858e20447968f8b06820cc439f8a52820f25ec47a86cb0236294c20686e8820300547fa80e994ca039e0738a63019f097c067893a81cf204479688290b6902c6058825f019f1a344728820817f0d0403440b1858e042c639817d0839029610684de81370cec1a285e90aea05b4191883481230744400820280db1464194406b867a1ce2031c57d06e500f62b285c88057291c4bc8a5102a61ba2012c4ab1a9e22ac28f81ef09fe13e41de8d34802b00ac00a8a6714da281451486c50cea00944e0833b016e29642ae803d101a154c05f8a60807b0d1479687971f1615c401e8a8a804b00ac00a8a29004a29b4502813b0ad6299c33a86c5068a1b4c0358a59094a2acc1c18ec514c201b4031907280db1b141f883f307fe290a035c6d31d8a29842ba814280c7059c0d38fe70ae21b2201ec167033100962b58a050586299c5368675068a1b4c19c89ed027606ac32f81a1009e0e0c012870d0b6a1a340528a6a804b20d441b87ef0f2617ac176823504660b7c5aa8685205500560d0803d002a02c4012802b068a01b403589bf1fea235c40985710f322a2c0b3816d00c501ae33a80910a0601ac252855d19aa04d417b83ff0e9901ae33a80910a0601ac38a809b191102de0b6854d169d026e2b1850311ae15c42e185bf0e820c52048c6cf0dca1cb441588130ae215143cc8a8b02ce148c0cc89b7096a154c34187f714a101b653289bb068a3fd446b8123102615c451e84a30f32302c26c8a8a80d7235c12a858f065a1dd201ec015004a00ac50189ff03ca19d44b2803d0a2a27f42b1871505f612a412a403d940619d436589a109de20ac2ae855909621fdc34189f6802b068400a802b027615ac058802510a600f41a286eb0e5a204c40885710f323cb47628fe714be059c2f480638332295a01ec6cf016e04ec2b586750dca20ac4098799068a19847ce872d1fce2ae4346857102ce092c0d981af033207fc23a85d9014a19ac341849a802b00ac01280b1016e2fb409d8a0303ca19d406786eb0a7a204c3c5806d00c60d0400a89db012227f42628551094a27dc09c817e802b00ac01280b1016e079406786eb10321c9c5018675027615ac0d5806b0706197c0278015140202943428a9905be00f404d8699172a1fdc1e9835f0e16125c4fe84e10231018e5018ec513fa13142a88062819f04ec2b58852816f06844ff83451fea235c40988110ae23b143cc8f2d14b63f9c2f481670332294a058c0250056288c51382450cea02c405b89690a2a09545108545094e02fe38a82fa816f26ac4f786cf043a156425384af1992286a058c9ef0d9e288c5138675048a233c012802b02763e24281821d0dd6204c3c5806d0162277405b8341012228842a385510946287c50d8ab3073205fa048c87d00d20244159821b04ed02de05f80b7143d02c609d8b1f14421a1416f8551172a0d7c6d88a1a804b009405880cf05e20cec4df89bb0c8a18dc60889bd0d1a0292067c02b004a26ac4b4833d13ba033c28a8b1f1441033e012824500563fd440d87eb13560cf44ee8969144e2c7c5108f9303ce15d42b88295143e128c6058a1a814b1b542ec8ad8810b1c2c432406b87da029424c40698e2a3fb2012c02b0ad602c437d8069004a0ce403585031d7501ae1a2806b13d6197c0d08f9d0c7a1a3453486dd0bb2039c36a406b868a0b0c5f6813b0ad61b3c31f828d0dd63e74396881310221a3434985710fde1e64796879100da0b54067806b094a06640d38ab302ce0ddc14d8383064e06d42f585e705ba021410482530292173c2268785006e1c6c40e82ed046a041c32f8ad280d7278c0358a5481cf1c2c31340cf8bd23b144f28a5d00d71b542ec870b1fc1009601580b100d22fb409d856b0dfa1bec1228f890a061bac0128813143e1fbc2528ab30706245416e8a2505be197c1e9806b03722774029868520560a1a05bc13b094a2acc1c186eb10261f0439681290ae2286c0d383f1082202da012cbed02761bac40d87eb09463b145598a210aea0b742cc82cb05920f341cc8024817f1bac4088f2d0bd202de7628a2080d304ec2b58a6514460ce41a281ab070618dc6418ec50a06296c79388470a56204c34685710aea1e643e08a53049201a40d340b18df600ac50189ff117227bc0f2810d067215ac4ed813b03560e0c42986eb0162204c40c89fb0fde1c9c34284a5122a280401e809b04b205ea058c56b027606ac1c189ff03ca280c37d86eb1026206440887ef0e4e3cb434289150bce1fdc50085cb13fa00f447f870b0d1a2b42031c6611f3a1a34074402b8476033c05b802b149e299c5368a05145219d43698345017e1e7c7f38ab902ce092c03189c10aae20c4346868f14d617640ee86710daa)))) (q (q (q (ReplayFast.packedGroup 6 0x297c04d89be841f0d640c040e781ce083a113c05505bd088e11183db07ce30aa111cc3307c230a210fc09106c5087625f8b2284231c541ad8a9d08b6170a106c31115c609fa087c103021d08261ed88948357013402781aa834b069410483e707b22d62104cb6507b63ae206cc0d9041105e6266839102f1082e02682de84132d9476783cf1d8507c635e85db0bba00e416d41e980e22b820f2c34b0c760da204dca271406026c52b40d781ae3f5a0eec8050d5107466a88191183d07261ed8d90838b0cec12641b39ee218ea0d2cecf16be0f8475a419f88fe2a5c3014199912205260a482de832f1b1c40387e10716179c357871882a711fc0a9418186d2089c1b2417f93aa05b4540417d920e06ac1ce844282f71a1c48d8ab682f303f416d417592ae14444a7416f8ba223220b4c3bd02cf147c27b41618d72147c083414b82d22fb41ca8100801f120c229800e812724a436d8093120100a624a814b00ee1af401440fd8d7e03f2058c55b0161022e2e8808a80231b8c00840cf819e10fa0a2c1450f71055e38a826882ab157c17540cf8baa033a043c083010d054e2a985ac829b12ac0bd414b97f205ba0a4c0551e3905165f6844a82873c0478a83c9174904c636e86bd02621132091c6bf05ae048a09fc38b140d04e657182c711aa04d425e4131877a18ba094cf6d095611b2091c2e501fb0b2401c80fd0899046e0ff856710fa044c0d840b7867602da08cc9c50a85045e5418ab115ca347a086c031003e0fda083c6bf10f5040616c82df026e1132058c1f9016103ae164847081d30e54164803881cf11bc2638b7307b22e0a06cc8c516be0f5475e40cf872617c205fc115027d02ee34482868127175404940b18b021712052c1df0b15024e2eb803881171754195408589461402035c29d05223a1a01cc13d0071011e00581b4808719fc0494039826a00d2008c1a1002100ae08b874a804f12b423640119fea206c3f58813004e105c07380150d8600444f5802b149a121c4df833d00861a0c058402b8056143c4bf402b8d960b4c52086831e6e297c2a7814b0fba32ec52b838302a9004600a8ae31fea009c20b80e7008e1a0c015806b2106021412a8011195e04f409a8f6906ae20841318035084e00e2008c68321062b8c16384a3195e04f409a84cd08da00441d083ff0a9a132a042c2c7017620643f188130fde022c042833d0d1e173430389da80d7011c3418f370056197c28f881f00d6013401780759742242c5978f2b1d4501ae65780148057005402386831e6e3fd44088f2d0ada3cfc32f84870d960c6428f881f1da640ac1ab835f1d463bac410830f0662370c38581ef071239a468d802b05ce15dc45b80ea808f009c20b8015008e09540358119083501ae0138417008e095400a8ff500d601d405280bf0e9a05d205fc51900e9029625a84b3136d01d61fc837f146d01ae1638a990902100a023c015058e3fd440c87271026009c20b80e70dfa011c03a865f00d6029434780850177176446440a58d461d8c052406b891e1b0c40f851f1e420294035841f1369029610589e4810b26f419e89e880eb0054243801501ce009c20b80470cbe06342478319103e147c0528f211da601d4346868f0d42040475185d906a6021441040758d9609ac82185b70ec603bc1478349088e226c44b8292808f0054013865f008e158c03a8c89009a3da438a82c701760d0441082610e161cd415f835b0206172205dc71511ae15c42e1835506b6215438588a280eb1464023c01501ce009c20b8ff5102602ec05f80cf0cbe1a3c34686fd058e011c03a886900d6253c28789b480eb03641a08821061e1c2c0f7807481b33b4c46b8eeb0ae20d4c1aa8ea31b860c0415a830d133e065c61a40cf8e2a2b8c365826b20860acc1a08821061e0d9c13081f90402058406c840102e902fe16384170cbe02fc346868f019e3b14023c5030202176402340cf83fe159c38a86cb028a17241a0846b00d20acc4984047965a011a05fc6cb04d6410c15980be81771bf440989db00d6268476280a481631fb45568553149a02ec52f4043826229f45204027802a097c0138a03019e208432a8a69069a088c117886b1c79009e0588ff51026039c00a86c30cea009c02187ec81771c5484140438a8a20643938685008602ec08389bd0fee154c52e40bb8d0a15143fb841a813f1c2c39a402781ce19d40588ff510223cb440c872710261fbc00a868504be010c0748027013e041c32a89bd14ba02ec1638821210622144be820306ae079c6cd410784be027c342893b064a1a3434c869b1d0a18cc22783fd05660cbc14583328177097c04f86850dfa297452582c710421f742838cbb110a0d341548a5507060ac405d4027802a039c7fa88130fde204479680b1004e1a14163802915bd03a638a8f390d0a1fdc2b1802680872064393868f008618ca013c25f0d0a033c41083410b6a07c45258027147d02c600a8107002a039c7fa881301d21b0c33a87ed021a15140588119890e1b7a058c6850fce02c2086c5451549041e47d80b081d303a4243801481d33fd440980e7002a03a447d8a4d020e140c339824f028a16142c1834108c201a2083ca4d0dfa1bec65d8875038903a67fa88111e5a2064393881301ce005408387fb002a039c7fa881310321c9c086832501d1) (ReplayFast.packedGroup 6 0x8744d089b913560d142c8421d80e2097a0b7c117110d01de03b80ad00ad01b6088820d062e0b5c0b780eb00da022e02c851f011501b6088831705ae01b40b7c16f0cb904be09785130a2e274a104c2d7092a04f425e415f82be0c4a100cb7115da2b4c55a8b1505521d820afc15f02b2310a02ec05d174907e6341908280bb2b4c02e8b1483db073c83b81d583aa09341f483dd07c62dda0e9c3c7097e0f4410e40e19d46359473d8eeb1946038461a41c3856a2bb2000c001125e2f520c9c2cd0a1a145c4e64185845e0bdc49783db15a505de36e85d9165a18aa0bac18f07be221a0adc48f014904be0ba895a82230c5c32f40a5873e0b6a04fcd350f9611ca031c6390cb6123c0738011140a0b544278a6a80bb2bfc5c9849f15d9001e0528271000e0ebc00380a5062e018c32e805d05ba32bc35f82cb0dba1c54188868104261fdc2d085b30ab60d9c06b8fa50e76095c2804063800e029418b83110cba1b7402e82dd0596041c30883bd013e41e4031409f814a0b7416580070e2a0d9c7d280639336018c4e1847280bb0294003805d00db247c109405d8ac60b3c0364007814a09c418b865f0342029438a858d0622001c28c80eb073e027c16e8caf0d7e1ae4165801505320d542d490790b7216cc4a4860f0f0e0c142de873504a20344144817d07b62d5457f8b9315da2e94077805d0325027e05280070a320e7c07583170cbe1c541068311053208040fc85b9013e00540b580e7121216f40bb8208813f0b5c18b865f0622027c42a4007862e068432f80a50622001c58c82dd195e0e7c16580150222080483c815a82232c641cf871506ce3e940e9899b030a070c2c28aa0800f0c5c0d0865f014a1c54188811101d60e7c09782010e82001c00a815b82b6075612681c383860f7c1eb8b9a83872df41f28efa82ef176426b8ad90ce1056e63d81770925001e100835505ae1c540ad830f10aa12ac0e18261000d04be32f829882230b5c18b80a5041a0c4424a81d500da12f417740d196fa381411f8e92814b083418b80a5025e024c28f80eb01171a1c0bd83930736113401a82dd0222022c0f680d0842b1aec35e86b50baa022c16e83b1045506b606a81f2825f02941068317062204bc16e82c90246147c3fd865f04d104be18b83110cbe0684097851f0ff603ac03a412f825e125409e82d7041a12f418b865f0e020c4439a870b0e220952097c317062204bc28f82f4825f0b5c10683170622125409e812f048a0852097c13d092a128c16b820d062e0ab41b340a586220c5c097820d014a147c05a82dd05921af411487010cbe1cd438581ac82fb2e6c70b823f1d4102d605a817c845304bc16e8311059208a418b8306845f2e6c4578dc0814b04bc16e82c9062e0c4405287fb045e0d7c178422f86220c5c09782dd014a1fec0e98caf059208bc35c81070d7a0d9c38085f30cba0a3630c810c845f1fec1cf801505e21c0414641d38d721afc563810c814b0c4409782dd0d720b2c35f8cd509a61c0c052836720f2266c0e9858a814b1ae435f8fa5014a266a097c20d062e0c4416b812f05da0914117851f2052125409e82f9020a12f432e42f9892a0852129c4e101cd053e36e82e30212053a117c12f06220c5c17a812f05da091416b820d0946125409e822f08ce094c17c846d05fa0bee2f7873485f304bc17684a3048a0c441178495041a04f42338253099e0b5c18b82f884a7134438285f6845f04f424a82d7041a0c5c1888215897a196c1178734825f0b5c106831706221c043818357091e0be428f90290946125409e891b08da04bc39a870b045a08541978b2d04a50be624782f90ff6247c48d85f905b7093416d42f98946125409e84d108da197417784670be50bbe32e8ac904110ab6236865f05590bb618b82ef0a3e04f424a84a306ce0b5c10682ec85ef36bc5be81591a050bbe18b831105de0bd63fd80eb05e308a408642ef827a1254251836705ae083418b82ed88da1974156c735055a0bf2175c95d1ed20d42002c00506da0d9a0fbc1df03ed0b967c4839e85b7004424782f4849b093416d83d907b62e8216dcb9707c23c8216aca6d148611ec53042d38ad615b41cf422984720914114415b86ce056c18742d1965e2e82167c3170cbe17bc3fb42c396922e245aa84510b4d0ade4bf897308f625e208bc3cb046a045a104c22d0e690416082813d025d073610481cd1c09010e10d8042856b34641ed8d02856337fc721823516e10aa657682e7167d0a6611c8734851b123c1464079802227b45338a4313821b1403c428b8516265c23c8982852f11ec4fe4295922e2b2c1b1429395c60082148c21f049d0a3648d81a1049a2e841ed8f20851711dc23f89848507069400a427f80222602001c48f076608f4234800284ef3464681840f17a903c6109845301e109ae249845d08d2032c2454269834201d212fc95912b6254412ec4790825096638986d705fe3cac1b142578c2211ca09fc13f14110956335866d011e029a129c0e70029093e18b871306d1093677f8ef707ce2de211ccf2b1bd20d9a086c10d11822c9c11c8dec821b38ac1fa8dd480ab0b5c02a810d074907260e48d9481bf037c3b8424984920d82122c0c30489092606b83b31002125a122c0d30405049e2478127019d090e22c834a846703fc81282028137)) (q (ReplayFast.packedGroup 6 0x2a82003c317000200443dc851f0cbe16943bd820d058e001c657810b165a04cc0534007800201a41a6848103fe0c64546831703420d0438a87b9041a0c443428caf02160a6409981f31a0a029c019820504c609ac55f8009033619c406880c501b61a340038143037e0b0c038826f12c6051c4b0401180020c5c1888f890022055c3fd8111014900460008f89041a0c5c188848f03fe159c38a80690b86077c22d865f000e074c2768493018603dc1a8887d02360b1c09b846d1d8e1d52003c00103fe083418b8311002a113c07b81a104fe004443e8a67149e07cc42e82f68003001c18b831100760004011803f008a00f47be868700b2147c045403d807a0004011820d062e09c4021d0290a3e048c16e403d800e0d6c1ae8001004600fc01e804305ba0c4418b82c90002237401d87fb04d101162118420808707e402a403f885209d2011c03b05c2000401d800706a60d741ad83170622008c79c868b0342420c28f87fb1dfe370c5d080e500b600fc02181d5002a208412d807480870d6c6e183531dd606f415e8267080e0104022823d088230d42f68f228047001c1ae802300020c5c0fc82710a3d008e000803b000e0d741ad820d062e0c4401184d505ba32bc0758015047207540218045885e10b4815404385961afc65784d500ae053c066863900ee242a011c0070e9e00ec000804306a60c5c188802303aa10dc00a88210e1634d436e8bd28047001c01d800100860d748008459000e040c011404386a60d741ad83170622074c022801510420c3c0f7811309fe01cc04b8279086d000605a800700da010c1cf84c906ba1c1c3428311062e01b4021839f099a32bc00a80070a32123c1ae835b159208e4281803b06a60acc05788f300ba13a40d08001009101760368043073e13346578ac9000e23cc0578311062e005416e86bd0d721464264848f06ba0d6c11c8a6f0a0600ec1a982b307a618e481d804900020c0c0a8873b01a62a24338404984be0a2c6198dc1032a3282000c00102be2cac100826d1691010e0038353007601b4043850306b60acc18b831100860aec15e81a1015a039c27384dd09d2138412881c3010234d40248add0152007c16e818507821f2c12f80d50882047415882b9053a01740c7806f07b6249c6b14049810e00ec1888317000e0d6c1a98043057a068405680e7010234d403684e903860aec26e84e704a2099c28182b3041a012416e8caf00ae061410086bd0596113412f83bb022e3d540c187050cd101260738d3509d20e240e184e704ce0b5c3c087cb056204740e3829d039a2cac58a8b9b156a2df45c9804901da0c72040c311000e010c15d806d010e00ec18b835b06a60af40d080ad01ce1374273825109c213a410683bf08c207840408add04fa09e4054801b2056208416e8189068e14d4742408181ce13a4270835306b608341df846103c206dc1de831703420c4415d84dd09ce09441c481c304ce0d7405c851f0b1a02c42de82b102ca17ec07382d70226186c2368037023a0a741e28121044601c403780810132037c0ae4121967e2c545cd80ed15cd02b600a827f002232bc410830f14862814054870b03de09dc45882b102b20aa2021c00706ba00ec036808706b60acc18b83110086039c27081411a6a02b428f85c50e0a40ec1e0837d046d02b6043803b06220c5c00382b300da010c07381411a6a02b427384dd025e068427481c309c2140c1ad8495034e05d46578185024205bc12f4175841a0b5c09e80a71659050600380ad010e00ec18883170566010c073820d077a05040b2c2dd00ae11320a0c08700760c4418b8007056601b402180e709ce137409782d702ed04be15082508087004453389c1148627b43628042817312540a7813d00ad021e0368087091e1a143bd406d80da02d601d83ae811717cc4968214810f043c00340798bea20ec10a407782ea064a036c03b000e0d741ad820d062e0c4403682dd195e1ae41648107002a08e403b839f03722c6466a8053023e09a40b7812e80ef005425b81d480db00ec003835306ba0d6c1068317062201b41cf8ac9099e082411c80390e0e18e41ba80770b92073c00a8821049609ec485801100f212e410d89ec80ef0844247406d8076001c1a9835d06b60c5c188806d03aa0054187811300e6068413f801105aa29844e081e71b8101ce2e483010b0a2af2036c03b000e0d4c18b831102063b24022c1d3002a2084187829f03de10c427f403b841a0c5c088806d05ba02d4164808b0222001c10985ef205600ec07a83b480770c5c188800706b604440368caf041a02d416e86bf05821ae4164835d047201dc28f82130bde40ac2d0855b023e19741c1858d0a061af431882b300e60af414280b90d1a00ec33284d70a02021c0db8141008a045c10e8164808b221c0228165934226ac4e083451039011612f80451346269c12e89a8808b01144e389d913621b4c33b84790461011636780450dca018440c881b0efe1edc3ae824707de059411080ed088a3e8205ccacd0b7a19a2039c2c905961af435c86bf195e23cc05c906700760304039850081731af43354077800e0d74188835b00da0b7416482390d7a1ae41068111016a32bc318835305660c5c08384b70cba18441de83bf026201dc2f78053205619a420285330a6a156c3fd82c50172) (ReplayFast.packedGroup 6 0x285c50a89a5142200de3628162804b1b6438986bd1d2a02fc16f40118e260b641638045043e0602005c95d007e002c0008011004a0b7a010cd3508b23d340f284970e021c0c07b843c802300240248011011a0224571802110e200da008c03f0092002c0088008806b197c01a4011877e00047b480110c760922024c00105be0024005803f04860144024802480a30064044808f15c6008421b8bf91ff5009600082d90d7e1ae40124049807e002c00483bf069600460008f6905b2001c0bd865f002100f632e803c806b068401a403f801600040b082d8806b147c3fd8ed2801700240008569001600dc01a8d350ad200dc7b482d9000e03f41dd803f03660d2c124403f8d0610d201ac3bd006900de5718037004100d60f880fd1191002e0008009001619740008f6905be0b6404984950192005409e86b90592041c01a817902aa039c1d981511ea2021201bc68b0fcd002e16c80930cbe0f4a004c95d001200fc38980010df2138427486d900fe3a547b482df1e3a007c06e800b078217ec329861905221b6400082df0e263a5478e805102923da403f86310e2e0acc01b8359009208ec02a81cb00a608d443f40539c7e38bc3848e3a8093123c029828b00e207a45ab8b3105ce0122029ced11d9a33b45af8ead1c6e11540378ae6806f00047b486d900161c4c74a82df1e3a00640228461036e099c0288037029201fc31886f9091e07040eb805300ae0adc02c8af308122aa458381911371016611282350922331202bc27319da2d7c0e8893480ab280c4fb89a113de015433b833b1a210156501829713ed014e318848f00a60154038822504822d645548b5f00be08840714055851609cc60f81d103d5014e024807103920a2c0e8894c80932d645548b5f081e04fa022c2330301010e6cf81c0807f0004004803f00021c4c74a81490db201fc1098658807f0b6435e86bf0e263a540758f690db2096414882df0e263a5478e805100320b6435f8f690db200ec005846102e21a142b782850b12199408c403b8e26419c07f8180804b147c78e801f113a0f040d684fa8023009400a40098012004401d403d840e3b4a01dc65d000200e2008c6dd0012000416c86bf025e004428f87fb102d00e616c8b0f05923caa008c00105be004432e8009000204d401c80671e360b6407481048073004432e80010012245c247803b0d720b1c16480c9002a00e401f83750349004600082df0002002409e81390002245c008802f8cbe2c3a008c2d9059200441de81fd0071004609a86dd094613dc26682128013000416f80110002002432e802f045a21da004c6dd0022000428f87fb123e00242e881151e8613dc03c86190f89004600082df000200ec163803d0022008201ec03b05920b1c35c8135091e000401c803d0cba08b401f8375020a0a0a01fc65d026a128c27b84cd020a018a01ec6b909460ef427b83d3099a084c32f403b80020b62008c08d017a031c1408203107d002e06b8f710381001e11381b88003001c1388007041a0c5c008817b07260e6c22682dd041a00440038311062e00042b68fff06be05ec1c9839b089a0e5c3fd851f06ba0d5c34381330016033c096865d025200ec01e81a3084a0a3432e85fb007e043438581bb008608fc7088e131c122c746ba8dfd037a146a021ce871b1e3a6c74f8ea51d3206f4035851a807f2d4c5b78b1115fa2e145c78b97051e020c030844506de252c1dc403d8ada02740d8809703de0a3427f403b8ada10ac1d989048023001c000801106ba254a015c7b9004b147c0ea4011800e083418b801100860c5c00081a10cbe3e243fd82d11d45004618b80010342197c3dc851f0ff63a8c32f81a105a1001e0008011081600040088145062e147c18b820d00020044003802500560d6c1888f891ef232bc16e86b9020e06e4029891110ce062c7cc81d9133500ae099813b026e0b5c48e8027066d00961098011800e0d6c000801105a60e7c815813b09410046003835306b60004012856710da004443e81af04fa03d413c8db9021e0afc21980d31042006c21c4011862e08340008007004a197c1ad835d0ace00ac4368353062204cc09b82d71b72004415e827b1042005401d8253086500ee2b3849308ae2a341b585368023043c21980a7002100ae2e485c30206116c249402580021ee418b83110047147c3fd80098cbe056a003c0010622001c00480231d8a01a4436882f1bd20bea011c3170002001c0a2851f0622083400487fb00460b7465786b9020e06e402980bb0d7e1af41ba8681013e0aac1df84050ac2009429c80aa804705144178f79026e0b5c233802b045a0432008c4db09c61b02004c213000f0c4418b8001000e0b4c1cf8a6f027608340048685172a0d7c0da80a10536029c337870b060d00261888317001200540d0865f0002001c169839f14de0b9428c848f0276063410680ab05ba00440da806503f60c1c0a6870b051205f4145807116aa2cac5a48ab501de3f72008c6b9073e128c537821900a6030c06080c503720e8c10b8f9907a61a7415740098002001c243839e800f000418b831100221ee428f81ff0ace1c5403480070b8a136c2718acb060d001e0008011062e1ee428f80690ef616940038a8d0ace07fc18886850012008c46d81ae804704cc09b848880132a34255853b0802))) (q (q (ReplayFast.packedGroup 5 0x1e00082d905920b1c16586b90d7e0a4c0018001004a002c45d87fb0a3e059c00a815b000e15b401584590042125c31d83bd01ee011a005c2c700160a4c00180010cbe1964389824f06c607ec56780d7001a04c400f810080531fec28f8370804b000c000888a8017000400182d90d721afc16f813702660a4c0808f691116002c03f812f0cb200ec09840118382404428081df0011002e35c86bf002a1fec28f81670486001c1de86550499000e4ae80030e2a000416f800b1e7200441b480f300250046005800105be000c38a80111a2a066426780288023000c000804b0cbe00e2005c00105b21ae435f82df00061c54025829300160da414a87410c1e001c109802e801700047b480030e2a083c00082df1ed20b6416488f30d721afc35e80030e2a0d943a0816b01fe183c48482bf054a37ec338400380021df400140098086093a001c00100161c4c74a81490002000c00486871119000e000800b00061b64095400380020b64004800b0002004419a85450e260ba434586d900fe194c31886f90a063a5435f82c10d7a0b1c08f8295004a089c05182df050a0a1c092824b053e0acc15e8003086e0fc433286d7075613a427080450682024401b803f00920144029896d03ce26ba028c96b03ce26b2024c049144100fe028803f00aa014c4db81e712ed015623e805512aa06744e740558676079c4ca89930cea065a01fc03f0476026c4fc8a49136a291433a80b6807f00fc2ba87e51316263423f867503b901460288055137229444fe81c512f1015602a833b06421e6c3e884c3158a0e2c53f405592ae06744e84051948e29cc4c489cb02da01c45794037806e08ec04d805b1b3100de2818d9904e6016401b8575007e11fc5408057132900fe53a8987139229dc3628050806f00fc369803700aa29fc4c88057871601c45844055958a12743e687d70fb21dbc298817300ae255c0388b00806f29cc53d8a79006e272a022c00105be049436c807f0c621c4c37c85031d2a07040f1804500aa08ec04d8eb100b71dd402d8a210aea287a02dc33b06421e743cf876d0dfe05cc33a8a5280ab3ac4447805500b301242ba847f146501566a5805500b211fc0bf838b1d4d016601f81cb1a961b4c02b8991033a29fa02bc6c7158a12740b687d30f9a1c7c4ab89d10f6e17945fb405580aa15d44e48a7714ea0cec33a819e80ab29cc54989ca80a319d40a94045808a01445108a1f143a014e2ba82f280a30d1401f8965134227e40c389fa808b223c0228345009211fc519847d145d01264b78a35033a28b2022c04513e227d423e89f2808b00fc23f89a7142628343b58966807f) (ReplayFast.packedGroup 4 0x7406182651896000403e80c1009a0b7482b8caf01f603e403d801b000a0ae418b870306ae06ac3fd851f01c1000e105800192ba000c003800118761c5443681f7002e30ec15182ea800f000c00080070012052c059868911222fe47a18f6905be0b6408083750d72059c6a181a900210026557800300163a74003871315e20e7c00088bb0db204040198031003e12b432c846d02120ef416382590702118c00481f503f60034230836280131b6412781c100120af421d81da8017001c001800b003200b405e80cb15c62fb4020865f002a0e94015400b8006000400584850069002e00a800100060404005865f0042000400181f5002a001c0198031003e008c1d3800f08ca0252011c65f091e008c2b5813b054e0362010c00300020924015810106ea0362005c0030002040432f80331e560b8c0018001111600a2003c0070526000c00081010baa007c0188f430296002c16380270d821b64010400b800e0a4c0018001020200cc00587131176194c012836319c2035c82285d2804b001c14980030002040401988f3003e00c407840218a3e1fec01e865d024e033c0f6400b8526000c0008007020200c47a18021019e00c4093801f000600040a587fb0a3e002c0f6803c80430a4c0018001000e04047a1814b0cba002e01886dd02d1)) (q (ReplayFast.packedGroup 1 0x1c54105804d00fa0c4465780c3018203e407d8c4a8007000c000807d20ae03ec009804f04260c4418b8001009a32bc32f81a100fa030407d80f900f6) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27854 : (runProg 6 (evenMask 217) (s27854,get4 s27854 0) p27854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z804 96),(R Z5449 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1911 117),(R Z6957 u82 82),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2632,(R Z7539 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5825 u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2048,(R Z7130 u28 28),Z2048,Z2048⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7693 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4524,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R Z6779 u82 82),Z1379,Z1379⟩,⟨(R u107 Z2241 107),Z7269,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3201 126),Z7815,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z635,(R (R Z4847 u76 76) u100 100),Z635,Z635⟩,⟨Z1706,Z6863,Z1706,Z1706⟩,⟨Z2431,Z7417,Z2431,Z2431⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z922 20),(R Z5525 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1955,Z7001,Z1955,Z1955⟩,⟨Z2658,Z7572,Z2658,Z2658⟩⟩,⟨⟨Z290,Z4212,Z290,Z290⟩,⟨(R u71 Z1161 71),Z6716,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z7165,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2888,Z7725,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),Z4624,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),(R Z6799 u82 82),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,Z7295,Z2295,Z2295⟩,⟨Z3325,Z7844,Z3325,Z3325⟩⟩,⟨⟨Z680,(R Z4954 u100 100),Z680,Z680⟩,⟨(R Z1760 u100 100),Z6879,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2481,Z7456,Z2481,Z2481⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3927 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R (R Z5660 u100 100) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z7050,Z1977,Z1977⟩,⟨Z2678,Z7599,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z320 71),Z4340,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z6737,Z1235,Z1235⟩,⟨Z2161,Z7200,Z2161,Z2161⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7751 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,(R Z4698 u120 120),Z493,Z493⟩,⟨Z1553,Z6817,Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z7333 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R Z5000 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z6896,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2502,Z7481,Z2502,Z2502⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5691 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R Z7082 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2749 117),Z7622,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4470 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z6754 u28 28),Z1341,Z1341⟩,⟨(R u107 Z2220 107),Z7242,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7783,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z561,(R Z4778 u76 76),Z561,Z561⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6844 u28 28),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2384 126),Z7379,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3443⟩,⟨⟨Z754,(R Z5248 u100 100),Z754,Z754⟩,⟨Z1834,Z6924,Z1834,Z1834⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7506 u82 82),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5458,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z6974,Z1925,Z1925⟩,⟨Z2640,(R Z7548 u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5866 u120 120),Z1129,Z1129⟩,⟨Z2055,Z7139,Z2055,Z2055⟩,⟨(R u126 Z2816 126),Z7703,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4542 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6785,Z1390,Z1390⟩,⟨Z2255,Z7274,Z2255,Z2255⟩,⟨(R u63 Z3231 63),Z7822,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z650,(R Z4861 u76 76),Z650,Z650⟩,⟨Z1724,Z6867,Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z7428,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5530 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1962,Z7011,Z1962,Z1962⟩,⟨Z2662,Z7583,Z2662,Z2662⟩⟩,⟨⟨Z295,Z4228,Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z6721 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z7178 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2904 u64 64),(R Z7734 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z453,(R Z4640 u120 120),Z453,Z453⟩,⟨Z1485,(R Z6803 u82 82),Z1485,Z1485⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,Z3337⟩,⟨⟨Z691,Z4964,Z691,Z691⟩,⟨(R Z1764 u100 100),Z6884,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2487,Z7461,Z2487,Z2487⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5666 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1987 7),Z7055,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u20 Z2682 20),Z7608,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4348,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6741,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2173,(R Z7209 u82 82),Z2173,Z2173⟩,⟨Z3018,(R Z7756 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),(R Z4722 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1572 63),Z6827,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2354 62),Z7347,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩,⟨⟨(R u7 Z723 7),Z5013,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,⟨Z2506,(R Z7490 u82 82),Z2506,Z2506⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5699 u100 100) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7090 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7628,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4482 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,Z6759,Z1359,Z1359⟩,⟨(R u107 Z2224 107),(R Z7250 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7791,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4814 u76 76) u100 100),Z602,Z602⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6849,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2391 126),(R Z7399 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3449⟩,⟨⟨Z776,(R Z5253 u100 100),Z776,Z776⟩,⟨Z1838,(R Z6932 u82 82),Z1838,Z1838⟩,⟨Z2582,(R Z7516 u82 82),Z2582,Z2582⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5481,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z6983,Z1945,Z1945⟩,⟨Z2645,(R Z7553 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u7 Z1139 7),Z6029,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z7150,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z2833 63),Z7709,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4560,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6789,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2259,Z7279,Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z7827,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R Z4876 u76 76),Z654,Z654⟩,⟨Z1743,Z6871,Z1743,Z1743⟩,⟨Z2459,(R Z7445 u28 28),Z2459,Z2459⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5559,Z969,Z969⟩,⟨Z1968,Z7022,Z1968,Z1968⟩,⟨Z2666,(R Z7589 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z4316,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z6726,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z7183,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7738 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4652,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6808 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),(R Z7309 u82 82),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3353⟩,⟨⟨(R Z702 u94 94),Z4977,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,Z6888,Z1771,Z1771⟩,⟨Z2491,Z7468,Z2491,Z2491⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3992 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5680 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z7064,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2686 20),Z7613,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z329 71),Z4380,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6745,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u122 122),Z7219,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7762 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4740 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u127 127),Z6834,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2362 62),(R Z7357 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3422⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,Z6912,Z1826,Z1826⟩,⟨(R u121 Z2535 121),(R Z7495 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4044 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1086,(R Z5714 u120 120),Z1086,Z1086⟩,⟨Z2035,Z7100,Z2035,Z2035⟩,⟨(R (R u117 Z2771 117) u125 125),Z7637,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4487 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1367,(R Z6765 u82 82),Z1367,Z1367⟩,⟨(R u107 Z2232 107),(R Z7254 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3116,Z7800,Z3116,Z3116⟩⟩,⟨⟨Z620,(R Z4821 u76 76),Z620,Z620⟩,⟨(R u1 Z1674 1),Z6854,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,(R Z7405 u82 82),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R Z782 u32 32),Z5421,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,⟨(R Z2607 u122 122),(R (R Z7522 u28 28) u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5492,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R Z6993 u28 28),Z1951,Z1951⟩,⟨Z2649,(R Z7562 u82 82),Z2649,Z2649⟩⟩,⟨⟨Z270,(R Z4206 u100 100),Z270,Z270⟩,⟨(R u7 Z1146 7),Z6577,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7156,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u117 Z2863 117),Z7714,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z6794 u82 82),Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z7285,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3319,Z7834,Z3319,Z3319⟩⟩,⟨⟨Z675,(R Z4887 u76 76),Z675,Z675⟩,⟨Z1756,Z6875,Z1756,Z1756⟩,⟨(R Z2475 u64 64),(R Z7450 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z5655 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1973,Z7046,Z1973,Z1973⟩,⟨(R u20 Z2673 20),(R Z7593 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4324 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u32 32),Z6732,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,Z7195,Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z7746 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4668,Z484,Z484⟩,⟨(R u62 Z1509 62),Z6813,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,(R Z7322 u28 28),Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u7 Z707 7),(R Z4995 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u43 43),Z6892,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2498,Z7475,Z2498,Z2498⟩,Z3658⟩⟩,⟨⟨⟨Z88,(R Z4006 u76 76),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5685 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z7075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7618,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4400,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z6749,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z7223,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7773,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z551,(R (R Z4748 u76 76) u120 120),Z551,Z551⟩,⟨(R u96 Z1640 96),(R Z6840 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2368 62),Z7367,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3428⟩,⟨⟨(R u71 Z746 71),(R Z5054 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z6919,Z1830,Z1830⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7499 u82 82),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4074 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1105,Z5768,Z1105,Z1105⟩,⟨Z2042,Z7112,Z2042,Z2042⟩,⟨(R u62 Z2787 62),Z7654,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4502 u100 100) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,Z6772,Z1373,Z1373⟩,⟨(R u107 Z2237 107),Z7265,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3120 u122 122),Z7809,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z628,(R (R Z4842 u76 76) u100 100),Z628,Z628⟩,⟨(R u65 Z1698 65),Z6859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),Z7412,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3501⟩,⟨⟨(R u96 Z794 96),(R Z5444 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1899,(R Z6948 u82 82),Z1899,Z1899⟩,⟨(R (R Z2612 u82 82) u122 122),(R (R Z7529 u28 28) u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R (R Z5451 u100 100) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1914 117),(R Z6961 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2633,(R Z7541 u82 82),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5854 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2049,(R Z7131 u28 28),Z2049,Z2049⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7695 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4526,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1385,Z6780,Z1385,Z1385⟩,⟨Z2242,Z7270,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z7818,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z646,(R Z4852 u76 76),Z646,Z646⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z7418,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R Z5526 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1956,Z7003,Z1956,Z1956⟩,⟨Z2659,(R Z7578 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z6717 u82 82),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7168,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2899 u64 64),Z7728,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z436,Z4628,Z436,Z436⟩,⟨(R Z1470 u61 61),(R Z6800 u82 82),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2299,Z7296,Z2299,Z2299⟩,⟨Z3326,Z7851,Z3326,Z3326⟩⟩,⟨⟨Z683,Z4955,Z683,Z683⟩,⟨(R Z1761 u100 100),Z6880,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2482,Z7457,Z2482,Z2482⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R Z5661 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1981 7),Z7051,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2679 20),Z7603,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z6738 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,(R Z7203 u82 82),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z496,(R Z4700 u120 120),Z496,Z496⟩,⟨Z1564,Z6822,Z1564,Z1564⟩,⟨(R Z2347 u125 125),Z7337,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),Z5002,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z6897,Z1819,Z1819⟩,⟨Z2503,Z7484,Z2503,Z2503⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5693 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z7084 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2758 117),Z7623,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4471 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,Z6756,Z1352,Z1352⟩,⟨(R u107 Z2221 107),Z7243,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3071,Z7784,Z3071,Z3071⟩⟩,⟨⟨Z564,(R Z4782 u76 76),Z564,Z564⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6845 u28 28),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u126 Z2386 126),Z7390,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩,⟨⟨Z758,(R Z5250 u100 100),Z758,Z758⟩,⟨Z1835,Z6925,Z1835,Z1835⟩,⟨Z2566,(R Z7510 u82 82),Z2566,Z2566⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6976,Z1928,Z1928⟩,⟨Z2642,(R Z7549 u82 82),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4110 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5957,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z7145,Z2058,Z2058⟩,⟨(R u126 Z2818 126),Z7705,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4544 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6786,Z1391,Z1391⟩,⟨Z2256,Z7275,Z2256,Z2256⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7823,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,(R Z4862 u76 76),Z651,Z651⟩,⟨Z1726,Z6868,Z1726,Z1726⟩,⟨(R Z2451 u127 127),Z7436,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5539 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z7014,Z1963,Z1963⟩,⟨Z2663,Z7584,Z2663,Z2663⟩⟩,⟨⟨Z296,Z4232,Z296,Z296⟩,⟨(R u71 Z1171 71),Z6723,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7179,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2939 57),(R Z7735 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z458,Z4642,Z458,Z458⟩,⟨Z1487,(R Z6804 u82 82),Z1487,Z1487⟩,⟨Z2313,Z7301,Z2313,Z2313⟩,Z3339⟩,⟨⟨Z696,(R Z4967 u100 100),Z696,Z696⟩,⟨Z1765,Z6885,Z1765,Z1765⟩,⟨Z2488,Z7463,Z2488,Z2488⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5667 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2683,Z7609,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z326 71),(R Z4358 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6742,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2175,(R Z7210 u82 82),Z2175,Z2175⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7759 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4724 u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1574 u32 32),(R Z6829 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),(R Z7353 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3412⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z6901,Z1823,Z1823⟩,⟨Z2507,(R (R Z7491 u28 28) u82 82),Z2507,Z2507⟩,Z3696⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4030 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1079,(R Z5700 u100 100),Z1079,Z1079⟩,⟨Z2030,(R Z7092 u82 82),Z2030,Z2030⟩,⟨(R (R u117 Z2767 117) u125 125),Z7630,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4483 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,Z6760,Z1361,Z1361⟩,⟨(R u107 Z2225 107),(R Z7251 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7792,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R Z4816 u76 76),Z606,Z606⟩,⟨Z1659,Z6850,Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R Z7400 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨(R Z779 u32 32),(R (R Z5255 u100 100) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1839,Z6933,Z1839,Z1839⟩,⟨Z2586,(R Z7517 u82 82),Z2586,Z2586⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5485 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,Z6985,Z1948,Z1948⟩,⟨Z2646,(R Z7557 u82 82),Z2646,Z2646⟩⟩,⟨⟨Z267,Z4196,Z267,Z267⟩,⟨(R u7 Z1141 7),Z6245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7153,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u63 Z2834 63),Z7710,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),Z6790,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2260,Z7280,Z2260,Z2260⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7828,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z657,(R Z4877 u76 76),Z657,Z657⟩,⟨Z1744,Z6872,Z1744,Z1744⟩,⟨Z2461,(R Z7447 u28 28),Z2461,Z2461⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z5563 u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1969,Z7029,Z1969,Z1969⟩,⟨Z2668,(R Z7590 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),(R Z4321 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z6727,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7185,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7741 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z472 90),Z4654,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6810,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2323,(R Z7311 u82 82),Z2323,Z2323⟩,Z3355⟩,⟨⟨(R Z703 u94 94),(R Z4991 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1787 u43 43),Z6889,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2493,Z7470,Z2493,Z2493⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R Z5681 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),(R Z7068 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2694,Z7614,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),Z4384,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z6746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u122 122),Z7220,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7764 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z547,(R Z4741 u76 76),Z547,Z547⟩,⟨(R u96 Z1637 96),Z6835,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2364 62),(R Z7358 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3424⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z6913,Z1827,Z1827⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7496 u82 82),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3712⟩⟩,⟨⟨⟨Z163,Z4056,Z163,Z163⟩,⟨Z1088,Z5761,Z1088,Z1088⟩,⟨Z2036,Z7101,Z2036,Z2036⟩,⟨Z2772,Z7641,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z362 71),(R Z4490 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R Z6769 u28 28),Z1369,Z1369⟩,⟨(R u107 Z2233 107),(R Z7256 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3117,Z7801,Z3117,Z3117⟩⟩,⟨⟨Z621,(R (R Z4838 u76 76) u100 100),Z621,Z621⟩,⟨(R u1 Z1675 1),Z6856,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2403,(R Z7406 u82 82),Z2403,Z2403⟩,Z3470⟩,⟨⟨(R Z783 u32 32),Z5423,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1876,Z6942,Z1876,Z1876⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z7524 u28 28) u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R Z5521 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1952,(R Z6994 u28 28),Z1952,Z1952⟩,⟨Z2651,(R Z7564 u82 82),Z2651,Z2651⟩⟩,⟨⟨Z287,(R Z4207 u100 100),Z287,Z287⟩,⟨(R u7 Z1148 7),Z6713,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7158,Z2083,Z2083⟩,⟨(R u117 Z2864 117),Z7719,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4578 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,(R Z6795 u82 82),Z1455,Z1455⟩,⟨(R u107 Z2271 107),Z7288,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3321,Z7837,Z3321,Z3321⟩⟩,⟨⟨Z676,(R (R Z4891 u76 76) u120 120),Z676,Z676⟩,⟨Z1757,Z6876,Z1757,Z1757⟩,⟨(R Z2477 u64 64),(R Z7451 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3895 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R Z5656 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1974,Z7047,Z1974,Z1974⟩,⟨Z2674,(R Z7594 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),Z4328,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1210 96),Z6733,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2157,Z7196,Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R Z7748 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4674,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1510 62),Z6814,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2342 u125 125),Z7325,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z710 7),(R Z4996 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1802 107),Z6893,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2499,Z7476,Z2499,Z2499⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4008 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5687 u100 100),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z7076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7619,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z334,(R Z4412 u120 120),Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6750 u82 82),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2216 107),Z7224,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3048 121),Z7776,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z553,(R Z4749 u76 76),Z553,Z553⟩,⟨(R u96 Z1649 96),(R Z6841 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2377 126),Z7370,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨(R u71 Z748 71),(R Z5210 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6920,Z1831,Z1831⟩,⟨(R u121 Z2547 121),(R Z7500 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4080,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R Z5771 u120 120),Z1106,Z1106⟩,⟨Z2044,Z7122,Z2044,Z2044⟩,⟨(R u62 Z2789 62),Z7683,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4504 u100 100) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,Z6773,Z1375,Z1375⟩,⟨(R u107 Z2238 107),Z7266,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3192 62),Z7810,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z629,(R (R Z4843 u76 76) u100 100),Z629,Z629⟩,⟨(R u65 Z1700 65),Z6860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u43 43),(R Z7413 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3503⟩,⟨⟨(R u96 Z798 96),(R Z5446 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1902,(R Z6950 u82 82),Z1902,Z1902⟩,⟨Z2613,(R Z7533 u82 82),Z2613,Z2613⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5452 u100 100),Z811,Z811⟩,⟨Z1919,Z6965,Z1919,Z1919⟩,⟨Z2634,(R Z7544 u82 82),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5855,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2052,(R Z7132 u28 28),Z2052,Z2052⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7699,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z387,Z4528,Z387,Z387⟩,⟨Z1386,Z6782,Z1386,Z1386⟩,⟨Z2253,Z7272,Z2253,Z2253⟩,⟨(R u126 Z3207 126),Z7819,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,(R (R Z4856 u76 76) u120 120),Z647,Z647⟩,⟨Z1720,Z6865,Z1720,Z1720⟩,⟨(R u107 Z2434 107),Z7419,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z5527 u100 100),Z930,Z930⟩,⟨Z1957,Z7009,Z1957,Z1957⟩,⟨Z2660,Z7581,Z2660,Z2660⟩⟩,⟨⟨Z293,Z4224,Z293,Z293⟩,⟨(R u71 Z1165 71),Z6718,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z7170,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2900 u64 64),Z7729,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z440,Z4630,Z440,Z440⟩,⟨(R Z1472 u61 61),(R Z6801 u82 82),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2306,(R Z7297 u28 28),Z2306,Z2306⟩,Z3328⟩,⟨⟨Z687,Z4959,Z687,Z687⟩,⟨(R Z1762 u100 100),Z6881,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2485,Z7458,Z2485,Z2485⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R Z5664 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1984 7),Z7053,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2680,Z7605,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4344,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6739,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2164,(R (R Z7205 u28 28) u82 82),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z499,Z4702,Z499,Z499⟩,⟨(R u63 Z1566 63),Z6823,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2348,(R Z7343 u28 28),Z2348,Z2348⟩,Z3386⟩,⟨⟨(R u7 Z720 7),Z5005,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6898,Z1820,Z1820⟩,⟨Z2504,Z7486,Z2504,Z2504⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z5695 u100 100) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z7088 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2761 117),Z7624,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,Z6757,Z1355,Z1355⟩,⟨(R u107 Z2222 107),Z7244,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3092 u64 64),Z7787,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4801 u76 76) u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6846 u28 28),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2388 126),Z7393,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨Z765,(R Z5251 u100 100),Z765,Z765⟩,⟨Z1836,Z6926,Z1836,Z1836⟩,⟨Z2570,(R Z7513 u82 82),Z2570,Z2570⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z5470 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z6980,Z1931,Z1931⟩,⟨Z2643,(R Z7550 u82 82),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4112 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z6005,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z7147,Z2071,Z2071⟩,⟨Z2825,Z7707,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),Z4548,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,Z6787,Z1392,Z1392⟩,⟨Z2257,Z7276,Z2257,Z2257⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7824,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4865 u76 76) u120 120),Z652,Z652⟩,⟨Z1729,Z6869,Z1729,Z1729⟩,⟨Z2454,Z7438,Z2454,Z2454⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5544,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,Z7018,Z1965,Z1965⟩,⟨Z2664,Z7586,Z2664,Z2664⟩⟩,⟨⟨Z297,(R Z4244 u120 120),Z297,Z297⟩,⟨(R u71 Z1172 71),Z6724,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7180,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2940 57),(R Z7736 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4644,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1490,(R Z6805 u82 82),Z1490,Z1490⟩,⟨(R Z2316 u61 61),Z7303,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3341⟩,⟨⟨(R Z699 u94 94),Z4969,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1766,Z6886,Z1766,Z1766⟩,⟨Z2489,Z7465,Z2489,Z2489⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5669 u100 100) u120 120),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z7061,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2684 20),Z7610,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4364,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z6743,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,(R Z7211 u82 82),Z2177,Z2177⟩,⟨(R u57 Z3020 57),(R Z7760 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4736 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1581 96),Z6832,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2358 62),(R Z7355 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3413⟩,⟨⟨(R u71 Z733 71),Z5019,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z6909,Z1824,Z1824⟩,⟨(R u57 Z2509 57),(R Z7492 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4038 u76 76) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1082,(R (R Z5705 u100 100) u120 120),Z1082,Z1082⟩,⟨Z2032,Z7096,Z2032,Z2032⟩,⟨(R (R u117 Z2769 117) u125 125),Z7632,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4484 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z6762,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),(R Z7252 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3107,Z7798,Z3107,Z3107⟩⟩,⟨⟨Z609,(R Z4818 u76 76),Z609,Z609⟩,⟨(R u1 Z1663 1),Z6851,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R (R Z7401 u28 28) u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z780,(R Z5256 u100 100),Z780,Z780⟩,⟨Z1842,Z6934,Z1842,Z1842⟩,⟨Z2587,(R Z7518 u82 82),Z2587,Z2587⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5488,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,Z6986,Z1949,Z1949⟩,⟨Z2647,(R Z7558 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z268,Z4200,Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z6545 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z7154,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z2842 63),Z7712,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4564,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),Z6791,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2261,Z7282,Z2261,Z2261⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7830,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z663,(R (R Z4880 u76 76) u120 120),Z663,Z663⟩,⟨Z1746,Z6873,Z1746,Z1746⟩,⟨Z2463,(R Z7448 u28 28),Z2463,Z2463⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),Z5566,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1971,Z7032,Z1971,Z1971⟩,⟨(R u20 Z2670 20),(R Z7591 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4322 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1195 20),Z6729,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7743 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4662 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6811,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2330,(R Z7314 u82 82),Z2330,Z2330⟩,Z3372⟩,⟨⟨(R Z704 u94 94),(R Z4992 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1788,Z6890,Z1788,Z1788⟩,⟨Z2495,Z7471,Z2495,Z2495⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1047 u53 53),(R Z5682 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1997 7),Z7069,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7615,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4392,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6747,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z7221,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3033 57),Z7769,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,(R Z4743 u76 76),Z548,Z548⟩,⟨(R u96 Z1638 96),Z6837,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2365 62),(R Z7359 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R Z5044 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z6915,Z1828,Z1828⟩,⟨(R u121 Z2541 121),(R Z7497 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4064,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1101,Z5762,Z1101,Z1101⟩,⟨Z2038,Z7102,Z2038,Z2038⟩,⟨(R u62 Z2783 62),(R Z7646 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4492 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,Z6770,Z1370,Z1370⟩,⟨(R u107 Z2234 107),Z7259,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3118 u122 122),Z7803,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z623,(R (R Z4839 u76 76) u100 100),Z623,Z623⟩,⟨(R u65 Z1689 65),Z6857,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2404 63),(R Z7407 u82 82),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3471⟩,⟨⟨(R u96 Z787 96),Z5424,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1894 u53 53),Z6944,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z7525 u28 28) u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5522 u100 100),Z917,Z917⟩,⟨Z1953,(R Z6995 u28 28),Z1953,Z1953⟩,⟨Z2655,(R Z7566 u82 82),Z2655,Z2655⟩⟩,⟨⟨Z288,(R Z4208 u100 100),Z288,Z288⟩,⟨(R u7 Z1149 7),Z6714,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z7160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7720,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z6796 u28 28) u82 82),Z1461,Z1461⟩,⟨(R u107 Z2274 107),(R Z7293 u82 82),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,Z7839,Z3322,Z3322⟩⟩,⟨⟨Z677,(R Z4896 u76 76),Z677,Z677⟩,⟨Z1758,Z6877,Z1758,Z1758⟩,⟨(R Z2479 u64 64),(R Z7452 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R Z5657 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1975,Z7048,Z1975,Z1975⟩,⟨(R u20 Z2675 20),(R Z7595 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1222 96),(R Z6734 u82 82),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2159,Z7197,Z2159,Z2159⟩,⟨(R u121 Z2962 121),(R Z7749 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4684 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),Z6815,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2344 u125 125),Z7326,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z713 7),(R Z4997 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),Z6894,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2500,Z7477,Z2500,Z2500⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5688 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),Z7078,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7620,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4416,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6751,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 Z2217 107),Z7225,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7777,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R (R Z4772 u76 76) u100 100),Z555,Z555⟩,⟨(R u96 Z1650 96),(R Z6842 u28 28),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u126 Z2380 126),Z7372,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3437⟩,⟨⟨(R u71 Z749 71),(R Z5223 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,Z6921,Z1832,Z1832⟩,⟨(R u121 Z2548 121),(R Z7501 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4082,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1118,Z5772,Z1118,Z1118⟩,⟨Z2046,Z7123,Z2046,Z2046⟩,⟨(R u62 Z2790 62),(R Z7690 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4506 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,Z6775,Z1376,Z1376⟩,⟨(R u107 Z2239 107),Z7267,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3193 62),Z7812,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z631,(R (R Z4844 u76 76) u100 100),Z631,Z631⟩,⟨(R u65 Z1701 65),Z6861,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2428 107),Z7415,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3505⟩,⟨⟨Z799,(R Z5447 u100 100),Z799,Z799⟩,⟨(R u117 Z1903 117),(R Z6953 u82 82),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2619,(R Z7535 u82 82),Z2619,Z2619⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5454,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6966,Z1924,Z1924⟩,⟨Z2635,(R Z7547 u82 82),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5860 u120 120),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2054,(R Z7133 u28 28),Z2054,Z2054⟩,⟨(R u126 Z2815 126),Z7701,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z6783 u28 28),Z1388,Z1388⟩,⟨Z2254,Z7273,Z2254,Z2254⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7820,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z649,(R Z4860 u76 76),Z649,Z649⟩,⟨Z1723,Z6866,Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z7421,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R Z5529 u100 100) u120 120),Z943,Z943⟩,⟨Z1961,Z7010,Z1961,Z1961⟩,⟨Z2661,Z7582,Z2661,Z2661⟩⟩,⟨⟨Z294,Z4226,Z294,Z294⟩,⟨(R u71 Z1167 71),Z6720,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z7174 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2903 u64 64),(R Z7733 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z447,(R Z4638 u120 120),Z447,Z447⟩,⟨(R Z1473 u61 61),(R Z6802 u82 82),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2308,Z7298,Z2308,Z2308⟩,Z3335⟩,⟨⟨Z689,(R Z4963 u120 120),Z689,Z689⟩,⟨Z1763,Z6883,Z1763,Z1763⟩,⟨Z2486,Z7459,Z2486,Z2486⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3963 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5665 u100 100),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1986 7),(R Z7054 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2681 20),Z7607,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4346,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6740,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2166,(R Z7207 u82 82),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z514,Z4704,Z514,Z514⟩,⟨(R u63 Z1569 63),Z6825,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2351 62),Z7346,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),Z5010,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z6899,Z1821,Z1821⟩,⟨Z2505,(R Z7489 u82 82),Z2505,Z2505⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5696 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z7089 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2764 117),Z7625,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6758,Z1358,Z1358⟩,⟨(R u107 Z2223 107),(R Z7249 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7788,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4810 u76 76) u120 120),Z599,Z599⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6847 u28 28),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2390 126),(R Z7398 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3447⟩,⟨⟨Z771,(R Z5252 u100 100),Z771,Z771⟩,⟨Z1837,Z6928,Z1837,Z1837⟩,⟨Z2581,(R Z7515 u82 82),Z2581,Z2581⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z5471,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,(R Z6982 u28 28),Z1937,Z1937⟩,⟨Z2644,(R Z7552 u82 82),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z6009,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7148,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u63 Z2830 63),Z7708,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4558,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1393,Z6788,Z1393,Z1393⟩,⟨Z2258,Z7278,Z2258,Z2258⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7825,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,(R Z4866 u76 76),Z653,Z653⟩,⟨Z1732,Z6870,Z1732,Z1732⟩,⟨Z2455,Z7440,Z2455,Z2455⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5548 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z7020,Z1966,Z1966⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨(R u71 Z1174 71),Z6725,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7182,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2945 57),(R Z7737 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,Z4650,Z462,Z462⟩,⟨(R (R Z1495 u94 94) u125 125),Z6807,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),(R Z7308 u82 82),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3351⟩,⟨⟨(R Z701 u94 94),Z4971,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1768,(R Z6887 u82 82),Z1768,Z1768⟩,⟨Z2490,Z7466,Z2490,Z2490⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3990 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,(R Z5670 u100 100),Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z7062,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2685 20),Z7612,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4376 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z6744,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z7217 u28 28),Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z7761 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4739 u76 76) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1582 96),Z6833,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),(R Z7356 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3415⟩,⟨⟨(R u71 Z736 71),Z5030,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z6911,Z1825,Z1825⟩,⟨(R u57 Z2515 57),(R Z7494 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4042 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1084,Z5710,Z1084,Z1084⟩,⟨Z2033,(R Z7097 u28 28),Z2033,Z2033⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7633 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z6764,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2230 107),(R Z7253 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3114,Z7799,Z3114,Z3114⟩⟩,⟨⟨Z615,(R Z4819 u76 76),Z615,Z615⟩,⟨(R u1 Z1672 1),Z6852,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2396,(R Z7404 u82 82),Z2396,Z2396⟩,Z3458⟩,⟨⟨(R Z781 u32 32),(R Z5419 u100 100),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1844,Z6939,Z1844,Z1844⟩,⟨Z2598,(R Z7520 u82 82),Z2598,Z2598⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5491 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,Z6990,Z1950,Z1950⟩,⟨Z2648,(R Z7559 u82 82),Z2648,Z2648⟩⟩,⟨⟨Z269,(R Z4205 u100 100),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z6549 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7155,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2848 u53 53),Z7713,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4568,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z6793 u82 82),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2262,Z7283,Z2262,Z2262⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩,⟨⟨Z666,(R (R Z4886 u76 76) u120 120),Z666,Z666⟩,⟨Z1755,Z6874,Z1755,Z1755⟩,⟨Z2472,(R Z7449 u28 28),Z2472,Z2472⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u20 Z974 20),(R Z5653 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1972,(R Z7043 u28 28),Z1972,Z1972⟩,⟨Z2671,(R Z7592 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),(R Z4323 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1201 20),Z6731,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2145,Z7194,Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z7745 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4666,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1499 u125 125),Z6812,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z7320,Z2334,Z2334⟩,Z3373⟩,⟨⟨Z705,(R Z4994 u100 100),Z705,Z705⟩,⟨(R Z1790 u43 43),(R Z6891 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2497,Z7474,Z2497,Z2497⟩,Z3656⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4002 u76 76) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1049 u53 53),(R (R Z5684 u100 100) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),Z7070,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7616,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1317 90),Z6748,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z7222,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3046 121),Z7771,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z550,(R Z4744 u76 76),Z550,Z550⟩,⟨(R u96 Z1639 96),(R Z6839 u28 28),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2367 62),Z7364,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z6918 u82 82),Z1829,Z1829⟩,⟨(R u121 Z2542 121),(R Z7498 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4068,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1102,(R Z5765 u120 120),Z1102,Z1102⟩,⟨Z2041,Z7104,Z2041,Z2041⟩,⟨(R u62 Z2786 62),(R Z7648 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4494 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z6771,Z1372,Z1372⟩,⟨(R u107 Z2236 107),Z7262,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u122 122),Z7808,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z625,(R (R Z4841 u76 76) u100 100),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),(R Z7409 u82 82),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3472⟩,⟨⟨Z788,(R Z5443 u100 100),Z788,Z788⟩,⟨(R Z1897 u53 53),(R Z6947 u82 82),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z7527 u28 28) u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z919 20),(R Z5524 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1954,(R Z6996 u28 28),Z1954,Z1954⟩,⟨Z2656,Z7569,Z2656,Z2656⟩⟩,⟨⟨Z289,Z4210,Z289,Z289⟩,⟨(R u71 Z1158 71),Z6715,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z7162,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2884,Z7723,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z6797 u82 82),Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u100 100),Z7294,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3323,Z7841,Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z4925 u100 100),Z679,Z679⟩,⟨(R Z1759 u100 100),Z6878,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2480 u64 64),Z7455,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R Z5658 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1976,Z7049,Z1976,Z1976⟩,⟨Z2677,(R Z7596 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),Z4332,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6735,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2160,Z7198,Z2160,Z2160⟩,⟨(R u121 Z2963 121),(R Z7750 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4688,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6816,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2345 u125 125),Z7332,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R (R Z4999 u100 100) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),Z6895,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2501,Z7478,Z2501,Z2501⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5690 u100 100) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),Z7080,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7621,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4469 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6753,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 Z2219 107),Z7240,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3059 121),Z7782,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,(R Z4774 u76 76),Z557,Z557⟩,⟨(R u96 Z1651 96),(R Z6843 u28 28),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u126 Z2382 126),Z7375,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R Z5247 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z6922 u28 28),Z1833,Z1833⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7503 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3754⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R (R Z1123 u82 82) u94 94),Z5817,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2047,Z7124,Z2047,Z2047⟩,⟨(R u62 Z2792 62),(R Z7691 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4516,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,Z6777,Z1378,Z1378⟩,⟨(R u107 Z2240 107),Z7268,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7813,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z4846 u76 76) u100 100) u120 120),Z632,Z632⟩,⟨(R u65 Z1704 65),Z6862,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z7416,Z2429,Z2429⟩,Z3512⟩,⟨⟨(R u96 Z800 96),(R Z5448 u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u117 Z1905 117),(R Z6954 u82 82),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,(R Z7537 u82 82),Z2623,Z2623⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27854 ok27854)
