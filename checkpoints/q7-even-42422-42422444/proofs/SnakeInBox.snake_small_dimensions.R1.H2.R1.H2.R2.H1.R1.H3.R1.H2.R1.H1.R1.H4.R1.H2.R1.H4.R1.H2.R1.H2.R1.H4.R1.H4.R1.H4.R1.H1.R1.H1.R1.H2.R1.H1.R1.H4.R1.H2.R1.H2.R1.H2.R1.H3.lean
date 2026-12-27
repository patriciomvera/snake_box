import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s41144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 1044957173836922968) (lf 90117)) (node (lf 15100813471) (lf 8633895967397272535068) (lf 15100813471) (lf 15100813471)) (node (lf 14027448519) (lf 9150639019429028773972) (lf 14027448519) (lf 14027448519)) (node (lf 13355938164705535279146) (lf 1044926383081701398) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 11068532865974057410572) (lf 126450682888232) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609976631447) (lf 1071953476190060592) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192074449) (lf 7969849211738563002400) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 981884780365135883) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8265105209906579554348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761885) (lf 999900281473581064) (lf 761885) (lf 761885)) (node (lf 1153058410315055288) (lf 936859784576581674) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 1117012563415990362) (lf 10537361555) (lf 10537361555)) (node (lf 125908377182341) (lf 9150620988537844842550) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 7231916387398939181068) (lf 7181475939) (lf 7181475939)) (node (lf 3473693) (lf 122059750834270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1876131) (lf 8855392004271011168284) (lf 1876131) (lf 1876131)) (node (lf 131956429430928) (lf 9150621006130030886998) (lf 131956429430928) (lf 131956429430928)) (node (lf 1071985919098699946) (lf 8781505945485701529622) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 85771235688476) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1117010363385823272) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 6124985639985762959368) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464106941382832) (lf 1044957170078826528) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295408773) (lf 119855827861576) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220062870) (lf 9150593961442522431532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087583) (lf 8191246156226359771144) (lf 6376087583) (lf 6376087583)) (node (lf 17249018097) (lf 936853187909369904) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 1053967664244621323) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023044291) (lf 1080981565829988424) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789637) (lf 1044942875085275148) (lf 15369789637) (lf 15369789637)) (node (lf 3522857) (lf 8191246185913173721150) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 8486529180390187106332) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 9150639022727563657306) (lf 1744981) (lf 1744981)) (node (lf 16175177901) (lf 7305703371390492999706) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 9060286504) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 1080990361923141672) (lf 3288719401) (lf 3288719401)) (node (lf 16711885013) (lf 936831194992132104) (lf 16711885013) (lf 16711885013)) (node (lf 991349) (lf 7231979452087373643814) (lf 991349) (lf 991349))) (node (node (lf 118209782145171) (lf 1008922874092453972) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 1035927976699035702) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1044946176036126768) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 1117021359777448042) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7181262915) (lf 1117018059967332424) (lf 7181262915) (lf 7181262915)) (node (lf 135805726957799) (lf 7305658332095684329492) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 7969903274725300846660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 1035922479140667432) (lf 129204227498147) (lf 129204227498147)) (node (lf 990909030104334484) (lf 9150666050922397696102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 131407411994799) (lf 828759099197227040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 94567060275244) (lf 14026940553) (lf 14026940553)) (node (lf 131953275027628) (lf 981879282807144492) (lf 131953275027628) (lf 131953275027628)) (node (lf 120410684874907) (lf 936839991085285384) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 8781559997477323096102) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563844233) (lf 1026938369496236043) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 8634040096878999814198) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 936833394283855884) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 1071961177267748926) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 6241689613) (lf 8486484175180238897236) (lf 6241689613) (lf 6241689613)) (node (lf 9076870068535266164902) (lf 936857584076898324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 8191327255104513048646) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 981870486714122268) (lf 15100813457) (lf 15100813457)) (node (lf 14966972619) (lf 8486484176279750525014) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245323) (lf 7305703369191469744150) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 963886874261880872) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804653068439) (lf 114362363584580) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507191877809) (lf 7453376406470775062560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981046450943836164) (lf 1035927978913873974) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 8855401020266358947884) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 936853185225015304) (lf 15101305045) (lf 15101305045)) (node (lf 892989) (lf 8781623050071129653290) (lf 892989) (lf 892989))) (node (node (lf 120407194820755) (lf 1026943869403299936) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276495052932) (lf 981901273039798344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 8781442889593360089100) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 127557845844056) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 1876101) (lf 8486466129995403804700) (lf 1876101) (lf 1876101)) (node (lf 5704933395) (lf 8412724223781565628506) (lf 5704933395) (lf 5704933395)) (node (lf 893035) (lf 936857584211116054) (lf 893035) (lf 893035))) (node (node (lf 1187979) (lf 963856087935844363) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1053962166686400552) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 7305577260705321746440) (lf 66526963769429) (lf 66526963769429)) (node (lf 958547) (lf 7305703377987562766374) (lf 958547) (lf 958547))) (node (node (lf 14295474325) (lf 126452897726536) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 9150611975841031946284) (lf 2039993) (lf 2039993)) (node (lf 123710025195727) (lf 972891877848842248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 7305793455477668479024) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 1117018060974129252) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035945575395639430) (lf 1035947767908483144) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1044943974596919308) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 972891881472720958) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 8634112140179386712092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974708232082422267924) (lf 9150612004428334268512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211051) (lf 127555698114586) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 119852807553035) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 819749695013699628) (lf 62125695672361) (lf 62125695672361)) (node (lf 52233044189259) (lf 5903651732698609958920) (lf 52233044189259) (lf 52233044189259)) (node (lf 991351) (lf 7305793449980110340134) (lf 991351) (lf 991351))) (node (node (lf 12416376981) (lf 1035944471588290644) (lf 12416376981) (lf 12416376981)) (node (lf 4228259873) (lf 7896161326730020814902) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738600517664) (lf 7231790286609372577804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178765) (lf 127557308907568) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 819740897712603164) (lf 2214846487) (lf 2214846487)) (node (lf 120410416439491) (lf 1080992560946430024) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805324288167) (lf 8781415872393642328084) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 1071971073677705284) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 954863182198259752) (lf 15771984035) (lf 15771984035)) (node (lf 52232775720983) (lf 101164465954828) (lf 52232775720983) (lf 52232775720983)) (node (lf 1080995317913600174) (lf 1044931881311010848) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7674638256168252833928) (lf 1008900880973791243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275011216) (lf 1053936877918814252) (lf 131953275011216) (lf 131953275011216)) (node (lf 990912328639266970) (lf 936842190108573704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2039929) (lf 8191327237512327004198) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 1080981567373705302) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 936836692818788364) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227927) (lf 972885284000301124) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 12819095703) (lf 12819095703)) (node (lf 1495254454881517580) (lf 8412724220483030745172) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 136905372803303) (lf 936859783100186644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375437) (lf 972891882278027338) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 1053928081825792028) (lf 1368227) (lf 1368227)) (node (lf 16040845519) (lf 8486511197877514797142) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962059) (lf 882806692101259286) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 9060024331) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 1053958868151468072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 828739306377019400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419314385) (lf 1044943975939096608) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 1080963973643681803) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 8486484153190006341676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 7453367386077380771848) (lf 1826911) (lf 1826911)) (node (lf 2105565) (lf 909828291610361904) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 1053958868151468104) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007331) (lf 972878683977744396) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 130857454469230) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 8486484144393913319452) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (node (lf 7584194605) (lf 972891878788366358) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695889) (lf 1026906483658555403) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1035951066443415592) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 1044916486537379848) (lf 123709622509781) (lf 123709622509781)) (node (lf 811091) (lf 882806693175001126) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 131948912115719) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12752076954) (lf 8855491092258906521644) (lf 12752076954) (lf 12752076954)) (node (lf 122610245099727) (lf 8191327221019652587528) (lf 122610245099727) (lf 122610245099727)) (node (lf 3285391) (lf 1044942877501194288) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 1080990363466727526) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 1026943867054456904) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 999913475881549836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440941) (lf 1044957172092092478) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 162730942472200) (lf 9150666010240467468316) (lf 162730942472200) (lf 162730942472200)) (node (lf 117112149942421) (lf 8634112179761805312100) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449960495) (lf 936857584479551514) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473609) (lf 126452897726504) (lf 3288473609) (lf 3288473609)) (node (lf 3288670225) (lf 8264961094718503436332) (lf 3288670225) (lf 3288670225)) (node (lf 12765570287955624935450) (lf 7969687068957837836296) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 974951) (lf 7453376409769309945894) (lf 974951) (lf 974951))) (node (node (lf 14563942551) (lf 1080980466318344203) (lf 14563942551) (lf 14563942551)) (node (lf 1441185969645944864) (lf 8486457137089800208438) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025212121) (lf 7969660049559096819724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 1008892084880736284) (lf 4228112411) (lf 4228112411)) (node (lf 981897982089117834) (lf 8265105231896812109908) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 127008828350631) (lf 1044931880505704468) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 936859786455629894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 101165808132128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946225) (lf 891813892027105312) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 1812127763) (lf 1812127763)) (node (lf 1507476) (lf 8043735273822407524396) (lf 1507476) (lf 1507476)) (node (lf 6241869909) (lf 936845488643506184) (lf 6241869909) (lf 6241869909)) (node (lf 206716307144792) (lf 7010555475006696325162) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 972878684649324680) (lf 1008926172627337306) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 7305658327697637818380) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162395) (lf 909835988728627270) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 9150359765465805717532) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 131957033582820) (lf 1071971070456479764) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490125) (lf 8191327257303536304202) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 123159329751184) (lf 8634103164865969160278) (lf 123159329751184) (lf 123159329751184)) (node (lf 1071986469458690250) (lf 999900282413105174) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 774704907479523466) (lf 774704907143184412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 7969624018563054534664) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 127557308776480) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537312389) (lf 116557292929096) (lf 10537312389) (lf 10537312389)) (node (lf 855785096552431766) (lf 8412724198492798189612) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510338135) (lf 1044942874816839688) (lf 6510338135) (lf 6510338135)) (node (lf 210014640652382) (lf 127555698294832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888187405) (lf 1117015860944044043) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 1008923970718318664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418382426180) (lf 8191210129628363997196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326247) (lf 1044942878440718398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8412724189696705167388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 16175177963) (lf 7305631313796454940698) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 828744803935240200) (lf 15101272279) (lf 15101272279)) (node (lf 2023651) (lf 972878685722574886) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 136348502523976) (lf 12282224791) (lf 12282224791)) (node (lf 4094009373) (lf 963870381587365942) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708973726) (lf 5534689831825006821388) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3514795) (lf 8191246178216592326704) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 1117019160754192486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 1117015860944044104) (lf 1663051) (lf 1663051)) (node (lf 13208400242012120989734) (lf 936833394820726804) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178801) (lf 8191246189211708604484) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 963864884028997672) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510330671253) (lf 9150639028225121796196) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090831) (lf 1044926383752790048) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 131950724382760) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 8855256905078282829868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733373595) (lf 1044923083607244808) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798647) (lf 1044943976341749798) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 981902375571374166) (lf 10805747849) (lf 10805747849)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490649) (lf 936831195260567564) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293455) (lf 891817192172601406) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 1080949679992406044) (lf 6375858207) (lf 6375858207)) (node (lf 8634058124478159274122) (lf 8855401042256591503444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266394310) (lf 936856484565254164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 972891882009591878) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 11068532865974057410602) (lf 117653516124200) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 122610110881943) (lf 855780694075883568) (lf 122610110881943) (lf 122610110881943)) (node (lf 202317723697200) (lf 127555698163744) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 10403111059) (lf 100064618414134) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 8634031084182186917932) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 891813890416492552) (lf 794717) (lf 794717)) (node (lf 141303956185273) (lf 882806693443436586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404098780955983101962) (lf 1053962168632688730) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6778593349) (lf 9150593966940080570422) (lf 6778593349) (lf 6778593349)) (node (lf 9445746397715736690848) (lf 7305676342096147333132) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293467) (lf 127556637884486) (lf 3293467) (lf 3293467))) (node (node (lf 6509830161) (lf 8043600157037493141532) (lf 6509830161) (lf 6509830161)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 828747003898052630) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 1071975472529522776) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 1071984269562069086) (lf 155653)) (node (lf 10805813393) (lf 9150404801462079504412) (lf 10805813393) (lf 10805813393)) (node (lf 14966989007) (lf 9150666041026793046100) (lf 14966989007) (lf 14966989007)) (node (lf 13355929156955920744490) (lf 6494019608349008805910) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 11879686315) (lf 128649974579240) (lf 11879686315) (lf 11879686315)) (node (lf 118211661586583) (lf 130854232694894) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 7305793446681575456800) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190509587) (lf 1008906381149601846) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 127555697967112) (lf 15101305051) (lf 15101305051)) (node (lf 1121531562716496056) (lf 1044946175633473578) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 1117012562409111563) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358554259650) (lf 9150639002936354357302) (lf 125358554259650) (lf 125358554259650)) (node (lf 7181492323) (lf 7305703363693911605260) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 15570960568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 1417349) (lf 9150539909450900865052) (lf 1417349) (lf 1417349)) (node (lf 1728595) (lf 8855491115348650704982) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 936856484699471894) (lf 1941613) (lf 1941613))) (node (node (lf 647199) (lf 954848891969896476) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1008926169741606952) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 6493920521460625080328) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818463007429755056) (lf 828755801064947750) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1745045) (lf 123154362794056) (lf 1745045) (lf 1745045)) (node (lf 1515703) (lf 8486529189186280128556) (lf 1515703) (lf 1515703)) (node (lf 6376054863) (lf 1044943974328483848) (lf 6376054863) (lf 6376054863)) (node (lf 17249018081) (lf 7969849220534656024624) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 1053967666459263076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1117010363385823304) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132933) (lf 7453376395475658784780) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162411) (lf 1044943977952362558) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8634103132980131954716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972254741) (lf 9150666044325327929434) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676909) (lf 882806692369694746) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 9328721960) (lf 1695919) (lf 1695919)) (node (lf 7583703087) (lf 1117019159478976552) (lf 7583703087) (lf 7583703087)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 958565) (lf 936853187238281254) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 1026937272333533268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 1053942375476953142) (lf 12819292319) (lf 12819292319)) (node (lf 53332690051105) (lf 6493920523659648335884) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 8781560002974881234992) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489035404) (lf 1117024657037197323) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7181393995) (lf 1053968763756265544) (lf 7181393995) (lf 7181393995)) (node (lf 131407277777095) (lf 1044926382947483668) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 972891881875374148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 1080958476085461032) (lf 15772000427) (lf 15772000427)) (node (lf 990910679573102740) (lf 9150666053121420951658) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317913796814) (lf 7231916398394055458848) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1008900880974020652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867210) (lf 7969741112153366380552) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16577781943) (lf 972891879862108198) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139157) (lf 1035945571099918422) (lf 14564139157) (lf 14564139157)) (node (lf 14161584323) (lf 9150548930943806783542) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 8781343810401557757964) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 891820490707484740) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 7895981168451274506268) (lf 10671579287) (lf 10671579287)) (node (lf 7315431437) (lf 8634058127770183745620) (lf 7315431437) (lf 7315431437)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 1044953874094030918) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 1008892084880998428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040714443) (lf 8634058128869695373398) (lf 16040714443) (lf 16040714443)) (node (lf 131407546245291) (lf 7969786155846221561878) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3020136461) (lf 3473791) (lf 3020136461) (lf 3020136461)) (node (lf 11879686285) (lf 981901273039798312) (lf 11879686285) (lf 11879686285)) (node (lf 135804116066455) (lf 5460866824533992112136) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 936857584882204704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678052057092) (lf 1035927976698888203) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505339063) (lf 9150548925446248644652) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 7969849198544423469064) (lf 15101304989) (lf 15101304989)) (node (lf 761917) (lf 855785096081817648) (lf 761917) (lf 761917))) (node (node (lf 14698143899) (lf 1026943867054456843) (lf 14698143899) (lf 14698143899)) (node (lf 125358554259588) (lf 1008922871206674504) (lf 125358554259588) (lf 125358554259588)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 1071975470918910040) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 125355869618308) (lf 9150548916650155622428) (lf 125355869618308) (lf 125355869618308)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 7315742765) (lf 8191246163922941165590) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1080983764853276712) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 936830095480487944) (lf 66526426865737) (lf 66526426865737)) (node (lf 974947) (lf 936845490656772134) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 126450682888203) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 8634112148975479734316) (lf 12819194011) (lf 12819194011)) (node (lf 123710025195679) (lf 999913475613114376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195139) (lf 936856486444302384) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 1117018059967332363) (lf 88521223397517) (lf 88521223397517)) (node (lf 1035945575865442438) (lf 1053962166686400584) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1062977070778040516) (lf 7969903243938975268876) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326251) (lf 999913479236993086) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 8855473069064303984668) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726246480931749908) (lf 9150621011627589025888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211047) (lf 7305793443383040573466) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 123154362794024) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 7822239236948668891180) (lf 3288702993) (lf 3288702993)) (node (lf 52232909840411) (lf 828747002958528520) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 936856485773213734) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860629) (lf 1035944469373550603) (lf 14563860629) (lf 14563860629)) (node (lf 4094042145) (lf 8043735279319965663286) (lf 4094042145) (lf 4094042145)) (node (lf 1585320401457348640) (lf 7305577262904345001996) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195149) (lf 1071971072335527984) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 85766739132444) (lf 4228128799) (lf 4228128799)) (node (lf 129206509461699) (lf 1117021358502264904) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108608413863) (lf 7231916391796985692180) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 8191327254005001420868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (node (lf 8633859947400709554314) (lf 963870381587218472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 909811794976522266) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317645164718) (lf 8781442900588476366880) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 1080958476085690412) (lf 3691405347) (lf 3691405347)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1693419988264583256) (lf 1044953871946547238) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 828750302433935496) (lf 1117010364392734806) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 8634058111277509328950) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 6494001588452941152268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 999906881764573252) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 8486276978811053899804) (lf 14966579351) (lf 14966579351)) (node (lf 1495254456089526284) (lf 8486511196778003169364) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 136905372803301) (lf 972891878654148628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391821) (lf 999913480042299466) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 1400995) (lf 1080949679992668188) (lf 1400995) (lf 1400995)) (node (lf 132506252353743) (lf 8634085150467459645526) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411962027) (lf 891813891356016662) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 117656804573195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1080980466318344232) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 7305541231908302716936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419314353) (lf 8781541979780278698016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 8634058105779951190060) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 936856483759947784) (lf 53332690034775) (lf 53332690034775)) (node (lf 1941725) (lf 114361558761520) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 1053965465221333003) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1080980466318344264) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 999900281742016524) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 7305793463174249873470) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8634058096983858167836) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 8486529214475047567450) (lf 14295916691) (lf 14295916691)) (node (lf 893029) (lf 999913476552638486) (lf 893029) (lf 893029))) (node (node (lf 1302667) (lf 1035913683047514123) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1053965465221333032) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043093) (lf 8781316786604770230280) (lf 136903762043093) (lf 136903762043093)) (node (lf 811059) (lf 891813892429758502) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965446) (lf 131950455947336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1392794) (lf 9150638997438796218412) (lf 1392794) (lf 1392794)) (node (lf 122610245099679) (lf 1044953869933281288) (lf 122610245099679) (lf 122610245099679)) (node (lf 3318163) (lf 7453376415266868084784) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 1080990361923141643) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 1035951066443415624) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 127557308612620) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457325) (lf 1071984267414585406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 8855473108646722584676) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449927759) (lf 828753601639006240) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 126450682626059) (lf 3288604689) (lf 3288604689)) (node (lf 7583703081) (lf 8412535047308448284716) (lf 7583703081) (lf 7583703081)) (node (lf 12765561280206010400794) (lf 828750301493461000) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 974935) (lf 936857585284857894) (lf 974935) (lf 974935))) (node (node (lf 12416376969) (lf 1117009263874179079) (lf 12416376969) (lf 12416376969)) (node (lf 175925887369248) (lf 8634031089679745056822) (lf 175925887369248) (lf 175925887369248)) (node (lf 123710025212113) (lf 8191020978444014092300) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211535) (lf 1044957171152568368) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1026906483658653724) (lf 6375596059) (lf 6375596059)) (node (lf 1053955576127045770) (lf 8412679184486756958292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805726941383) (lf 8781442893991406600212) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 8191264204709729747014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300038) (lf 3219847) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538393350157) (lf 1080963973643681832) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311441748167) (lf 1071944680097038368) (lf 119311441748167) (lf 119311441748167)) (node (lf 202317723713644) (lf 114361558630432) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10134659219) (lf 1080958476085461003) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 761947) (lf 1044931879700398088) (lf 761947) (lf 761947)) (node (lf 141303956300009) (lf 7305703380186586021930) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878685320429704) (lf 1026940568519524363) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 936839991353720844) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 114362498351174) (lf 3195163) (lf 3195163))) (node (node (lf 2214846493) (lf 819740898920677404) (lf 2214846493) (lf 2214846493)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 136355080093924) (lf 8191327227616722354196) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539277) (lf 1071984268219891786) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 131955422773392) (lf 9150611998930776129622) (lf 131955422773392) (lf 131955422773392)) (node (lf 1071986469458690218) (lf 127555698081814) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774704907278172292) (lf 819740897712504843) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 1035945568885194792) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 1044912088490803208) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464107210014896) (lf 1071971071261786144) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1286293) (lf 116553870278667) (lf 1286293) (lf 1286293)) (node (lf 1107989974287311014) (lf 8486511174787770613804) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510338127) (lf 7453376393276635529224) (lf 6510338127) (lf 6510338127)) (node (lf 210014640652350) (lf 1071957878195994672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477261) (lf 1035953267681312868) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 1026938369496236104) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603345246266892386) (lf 7305793435686459179020) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3408169) (lf 7453376422963449479230) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 8486511165991677591580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569923) (lf 8855473103149164445786) (lf 14698569923) (lf 14698569923)) (node (lf 15906726117) (lf 936836693758312474) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 1116978477548142603) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1053967664244621352) (lf 16040583343) (lf 16040583343)) (node (lf 16711885015) (lf 7231799291609604079624) (lf 16711885015) (lf 16711885015)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 963886877550231636) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 981884780365283382) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 5682263784414951669772) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3383707) (lf 1044943977012838448) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 1080992560946429959) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6107553867) (lf 1035953265466703944) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777123) (lf 936836693355659284) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244337) (lf 1044943978355015748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 981879282806915112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990910679573217476) (lf 9150666049822886068324) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192090799) (lf 6494019613846566944800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 136348502523944) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 9150404810258172526636) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 828753600028393480) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130791) (lf 8781541983078813581350) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 1008923970718318599) (lf 12416458901) (lf 12416458901)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 6272586616372495335436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 972881985465417790) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 1116978477548240924) (lf 10805829787) (lf 10805829787)) (node (lf 5033730061) (lf 9150548947436481200212) (lf 5033730061) (lf 5033730061)) (node (lf 9076870068535266394278) (lf 7969876226739257507860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 999913479773864006) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 119852807815208) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 135804250415303) (lf 891809491094913072) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 1071957877122252832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 954863185621057590) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8855392013067104190508) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 909828288926007304) (lf 6510321693) (lf 6510321693)) (node (lf 136904835801273) (lf 7969876238833885413418) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590831888008332066826) (lf 1053962166686400523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 8634103147273783115830) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746396616225063072) (lf 7453250294686092181516) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375389) (lf 1071965575314260038) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884652048) (lf 8264961085922410414108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731143) (lf 8634112170965712289876) (lf 7449731143) (lf 7449731143)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473749) (lf 127558248693854) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 954848888547246108) (lf 15100813469) (lf 15100813469)) (node (lf 16040730831) (lf 8265123247394833252438) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164155175485482) (lf 8781415873493153955862) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 131948912115752) (lf 11611234445) (lf 11611234445)) (node (lf 135804653068487) (lf 882809988421550142) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363537) (lf 936856485370560544) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46731190509573) (lf 1008906378532012043) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 8486466138791496826924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 1071957875511640072) (lf 14832853205) (lf 14832853205)) (node (lf 1153058409375531192) (lf 8781559999676346351658) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698127515) (lf 1117012563684425818) (lf 14698127515) (lf 14698127515)) (node (lf 116561454579844) (lf 9150666024534118629430) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504023779) (lf 936845488911941644) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 130855843856494) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 1876141) (lf 8043744272225569259548) (lf 1876141) (lf 1876141)) (node (lf 5839167571) (lf 9150639020528540401750) (lf 5839167571) (lf 5839167571)) (node (lf 7584194667) (lf 7969876227838769135638) (lf 7584194667) (lf 7584194667))) (node (node (lf 647215) (lf 954848888546885643) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1026940568519524392) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 828743704423596040) (lf 66526426882121) (lf 66526426882121)) (node (lf 974965) (lf 1044928583178731558) (lf 974965) (lf 974965))) (node (node (lf 10537312389) (lf 125353386082376) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8634103141776224976940) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 936859782294880264) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17248952545) (lf 8191210149419573297200) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 1080989262411497479) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 1008926169741606984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 936857583540027404) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 8781541996272953114686) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8855464061865049227292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400632900) (lf 8486529217773582450784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080994218402152620) (lf 972878684917268506) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7600842271574581133446) (lf 116553870016523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703017) (lf 1117021358502264872) (lf 3288703017) (lf 3288703017)) (node (lf 1117015867454570708) (lf 8191029983444245594120) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 958549) (lf 7969849215037097885734) (lf 958549) (lf 958549))) (node (node (lf 10805764245) (lf 1026937269984591883) (lf 10805764245) (lf 10805764245)) (node (lf 105015575691422) (lf 1080963973643829302) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018337) (lf 828743704692031500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293449) (lf 972891880533196848) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 1080990361923141704) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 8781397857995132813332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 999913479639646276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 1116987273641295912) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 720652914045222924) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 7305703374689027883040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14027071633) (lf 963864884028997643) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 1026915279751938092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867162) (lf 1044926382142177288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16577650871) (lf 999913477626380326) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458889) (lf 1035945568885194763) (lf 12416458889) (lf 12416458889)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 828750301761896460) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 8043555121041219354652) (lf 12819095707) (lf 12819095707)) (node (lf 1495254456089526340) (lf 8855419056655101018196) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 132506789404901) (lf 8191246162823429537812) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195211) (lf 1044957172628963398) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 1026906483658915868) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 9150566962934502342742) (lf 14966972615) (lf 14966972615)) (node (lf 130307900334251) (lf 1044931880639922198) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906250925) (lf 1008922871206674472) (lf 15906250925) (lf 15906250925)) (node (lf 9076798002144061571270) (lf 5682227753418909384712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 7969885240535582031904) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537312403) (lf 1053942375476805643) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 1044939576281907208) (lf 14832803997) (lf 14832803997)) (node (lf 1711431637323710524) (lf 882806693846089776) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698111123) (lf 1026943869671735392) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1026937269984591944) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 891813890684928012) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 127558248497246) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 8634085152666482901082) (lf 14430150867) (lf 14430150867)) (node (lf 7584194661) (lf 1044943975268007958) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302673) (lf 1008892087498440732) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1117012562409111592) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 7969660047360073564168) (lf 66526963769417) (lf 66526963769417)) (node (lf 974931) (lf 1044931881713664038) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 128651921014856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1556650) (lf 8855473077860397006892) (lf 1556650) (lf 1556650)) (node (lf 123710025162959) (lf 127557308579848) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227907) (lf 7969876242132420296752) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 1117018061242564708) (lf 121506840682651) (lf 121506840682651)) (node (lf 8486466157489704943750) (lf 1080983764853276744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1044946173620207628) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 127557309022270) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 162730942472230) (lf 9150620974244193681436) (lf 162730942472230) (lf 162730942472230)) (node (lf 102762974726248130400518164) (lf 9150639026026098540640) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449960551) (lf 936856484967907354) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 123151745089547) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 7896026213243641315372) (lf 7583703085) (lf 7583703085)) (node (lf 12765570287955625001034) (lf 7305604282303086018568) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8121147479) (lf 7969876236634862157862) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764233) (lf 1053958868151468043) (lf 10805764233) (lf 10805764233)) (node (lf 175926021685296) (lf 8265096208204882935862) (lf 175926021685296) (lf 175926021685296)) (node (lf 1585320401457315872) (lf 7453151215494289850380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244301) (lf 8191327243009885143088) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 954848888546983964) (lf 6375612447) (lf 6375612447)) (node (lf 129207314800843) (lf 1117024657037197384) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143526599) (lf 7305703368091958116372) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473729) (lf 1044953873959813188) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 981884780365135912) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 114359545012250) (lf 52232641372183) (lf 52232641372183)) (node (lf 1076488969238724782) (lf 855785095008075808) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 1116987273641525292) (lf 3691405331) (lf 3691405331)) (node (lf 1810525) (lf 7231916385199915925512) (lf 1810525) (lf 1810525)) (node (lf 206716307161204) (lf 1044957170481479718) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 972865490509791368) (lf 1117010363385823243) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 8855419040162426601526) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 828753600296828940) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293463) (lf 127556503666756) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 8633850931400998748188) (lf 14966841503) (lf 14966841503)) (node (lf 12249124504285399777292) (lf 8634085149367948017748) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1117024664621465828) (lf 999913476418420756) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440973) (lf 127557309120586) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1859747) (lf 1116978477548503068) (lf 1859747) (lf 1859747)) (node (lf 132506252353681) (lf 9150593984532266614870) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411765419) (lf 114361558548502) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 702640716170477700) (lf 85764591550475) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061472918) (lf 7453115184498247565320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132506789224625) (lf 972891879459455008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108525670547) (lf 1116992771199516683) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 8855419034664868462636) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338139) (lf 7969876220142187741192) (lf 6510338139) (lf 6510338139)) (node (lf 17181802716) (lf 972878686393663536) (lf 17181802716) (lf 17181802716))) (node (node (lf 18143888236557) (lf 1080987063388209163) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1117009263874179144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 127555697999884) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 936856487383826494) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 8855419025868775440412) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698602707) (lf 8634103167064992415834) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 127557308694550) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 1053928081825431563) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1080987063388209192) (lf 16040452267) (lf 16040452267)) (node (lf 14564384981) (lf 5682272789415183171592) (lf 14564384981) (lf 14564384981)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 131948912115723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499757) (lf 9150666019036560490540) (lf 499757) (lf 499757)) (node (lf 1008928926708973774) (lf 8781623031379431981064) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3449251) (lf 936857585955946544) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 1117019160485757030) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 1053965465221333064) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219110) (lf 1071971069919608844) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506477) (lf 7453376426261984362564) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 10994466657705893576714) (lf 94562832187432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510599237781) (lf 9150621013826612281444) (lf 121510599237781) (lf 121510599237781)) (node (lf 110620845065368920025317422) (lf 7231871362397781671968) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 128649974317067) (lf 9731940489) (lf 9731940489)) (node (lf 62125695639569) (lf 8486322023603420708908) (lf 62125695639569) (lf 62125695639569)) (node (lf 12765570287405265141786) (lf 7305631303900850290696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 974903) (lf 7969885243834116915238) (lf 974903) (lf 974903))) (node (node (lf 14563860617) (lf 1117009264881107028) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 8855392018564662329398) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1044916486805815308) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244303) (lf 1071984266475061296) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 1035913683047612444) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173398212746) (lf 8486466160781729382484) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407143297191) (lf 114361558532116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 1044946177512521798) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416781) (lf 1116992771199516712) (lf 59926672416781) (lf 59926672416781)) (node (lf 122610110881991) (lf 101166210785318) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662171696) (lf 972878685319921696) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 8412670155297269645356) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 855785093397463048) (lf 6241869853) (lf 6241869853)) (node (lf 136905775456473) (lf 936845490925207594) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320413320) (lf 1026940571136852058) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4899512387) (lf 8634085132875273601078) (lf 4899512387) (lf 4899512387)) (node (lf 9445746397716005191840) (lf 1044926382410612748) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244315) (lf 972886383511928902) (lf 3244315) (lf 3244315))) (node (node (lf 2214830097) (lf 7822239228152575868956) (lf 2214830097) (lf 2214830097)) (node (lf 6375989323) (lf 8634103163766457532500) (lf 6375989323) (lf 6375989323)) (node (lf 136355549880550) (lf 1044953870738587668) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375445) (lf 999917878491463768) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 1417379) (lf 8412670146501176623132) (lf 1417379) (lf 1417379)) (node (lf 1080987069898670224) (lf 8634112172065223917654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1071986469458493610) (lf 1071957876451164182) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253969) (lf 85770967253020) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1053959967663112232) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 5534689829625983565832) (lf 48934106603593) (lf 48934106603593)) (node (lf 8892402629997261095088) (lf 8191327234213792120864) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295474325) (lf 117656804573256) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287310998) (lf 8634085127377715462188) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6376087639) (lf 936857583271591944) (lf 6376087639) (lf 6376087639)) (node (lf 210014640521278) (lf 7231979457584931782704) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 51129505521677) (lf 1035953265466703883) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 1035945568885194824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603345246266892356) (lf 936856484028383244) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3424553) (lf 936857586895470654) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8634085118581622439964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 15906726061) (lf 828753601236353050) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 94560953106443) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1080989262411497512) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 7305586267904576503816) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859795) (lf 127555698212902) (lf 1859795) (lf 1859795))) (node (node (lf 14429905047) (lf 981901273039798283) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 1008906378532159542) (lf 516151) (lf 516151)) (node (lf 1008928926440472734) (lf 5903624713299868942348) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178761) (lf 8781541988576371720240) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 1080992560946429963) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7181295691) (lf 1053967664244621384) (lf 7181295691) (lf 7181295691)) (node (lf 128108608643271) (lf 828753600833699860) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309873) (lf 8781541999571487998020) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 1008900880973791272) (lf 11745468587) (lf 11745468587)) (node (lf 990910679573217428) (lf 8855491124144743727206) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192058063) (lf 7305676353091263610912) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 136347495235595) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 954857684640268332) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066907) (lf 7231871349203642138632) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 7969903258232626429990) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 1008923973335646294) (lf 14563942549) (lf 14563942549)) (node (lf 6644359235) (lf 8412679167994082541622) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 7305604284502109274124) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 999903583229689918) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 6715389547731715719196) (lf 10805829783) (lf 10805829783)) (node (lf 6241738765) (lf 8265123246295321624660) (lf 6241738765) (lf 6241738765)) (node (lf 8781695141208057757862) (lf 8191237155624174780436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 127557309087814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 3473789) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651596) (lf 123151745351720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311441649815) (lf 972874284387729456) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107185) (lf 7305766425083811184672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 761941) (lf 114361558433800) (lf 761941) (lf 761941)) (node (lf 1153058410315186392) (lf 936857585553293354) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10404368998033136959498) (lf 1053962168901124186) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6778691653) (lf 8855464076158700388406) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 8781415867995595816972) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 114362766786634) (lf 3391773) (lf 3391773))) (node (node (lf 10805829789) (lf 8412535038512355262492) (lf 10805829789) (lf 10805829789)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535475786) (lf 936836693489877014) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3490133) (lf 1071978771064406110) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 963856087936204828) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893198023) (lf 8412697199984778100822) (lf 13893198023) (lf 13893198023)) (node (lf 131407546245347) (lf 7010555464011580047382) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 136347495497768) (lf 15906218155) (lf 15906218155)) (node (lf 122609976533143) (lf 1071961172771455038) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363505) (lf 1044942876427452448) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243008891726479364) (lf 1026920777309929483) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091751) (lf 8634040091381441675308) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 7305766411889671651336) (lf 14832853149) (lf 14832853149)) (node (lf 893021) (lf 1071971071932874794) (lf 893021) (lf 893021))) (node (node (lf 10671579283) (lf 1026943867054456839) (lf 10671579283) (lf 10671579283)) (node (lf 125357547602052) (lf 963886874261880904) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772459235) (lf 1044931879968833548) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 999917876880851032) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 15369347205) (lf 8412679153700431380508) (lf 15369347205) (lf 15369347205)) (node (lf 6107603027) (lf 9150666042126304673878) (lf 6107603027) (lf 6107603027)) (node (lf 7315742821) (lf 1044942875756363798) (lf 7315742821) (lf 7315742821))) (node (node (lf 81605370723245044590002182) (lf 963856091224653852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1035947767908483112) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 7231790284410349322248) (lf 53332287332425) (lf 53332287332425)) (node (lf 958563) (lf 828759099599880230) (lf 958563) (lf 958563))) (node (node (lf 117108525670533) (lf 125353654517832) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 8855464070661142249516) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 7969903241739952013320) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303889133792) (lf 1044939578966261808) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 85837127663781805736230924) (lf 1080989262411497483) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 1026940568519524424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 7969885229540465754124) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 936859785918758974) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 1035927981061849222) (lf 9150611967044938924060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400632852) (lf 8634103170363527299168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 999900282681540634) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 117656804573224) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 1117024657037197352) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 1044917586049024008) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 1044939578295173158) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 1026937272601968724) (lf 10134659209) (lf 10134659209)) (node (lf 4228358193) (lf 1116992771199664182) (lf 4228358193) (lf 4228358193)) (node (lf 1585320401457348696) (lf 7010429357724455305228) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 999913478297468976) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 774704900767809564) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 1117019159478976584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288199) (lf 6494019607249497178132) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 127557309071428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 100060390408232) (lf 15772016811) (lf 15772016811)) (node (lf 52232775721031) (lf 792710508083281932) (lf 52232775721031) (lf 52232775721031)) (node (lf 8855513644349823500462) (lf 936845490254118944) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 131953275027600) (lf 1035922479140896812) (lf 131953275027600) (lf 131953275027600)) (node (lf 999920078253801626) (lf 7305676339897124077576) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1117028512710705334) (lf 127557308825638) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14564139169) (lf 1053959967663112203) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 7305631306099873546252) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211543) (lf 114362364133444) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 1495245658788495372) (lf 9150566961834990714964) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 136904835916005) (lf 1044943975133790228) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342667) (lf 8781650087062056714310) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1035913683047874588) (lf 2886000675) (lf 2886000675)) (node (lf 16040714439) (lf 8412724221582542372950) (lf 16040714439) (lf 16040714439)) (node (lf 130307900137643) (lf 8781442895090918227990) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 1026937269984591912) (lf 15906218125) (lf 15906218125)) (node (lf 8191327264458147414166) (lf 5903588682303826657288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057660081) (lf 8191246169420499304480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220755) (lf 1080963975187660854) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 7305793433487435923464) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105581) (lf 891813893100847152) (lf 2105581) (lf 2105581))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47833655337027) (lf 1035944469373550664) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007363) (lf 114361558466572) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 1071978769453793374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 8412697168098940895260) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698586323) (lf 8855446081551400173658) (lf 14698586323) (lf 14698586323)) (node (lf 925805) (lf 936859783234404374) (lf 925805) (lf 925805))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1026943867054456872) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498056) (lf 8191020976244990836744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 128652189450312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1556634) (lf 9150620983040286703660) (lf 1556634) (lf 1556634)) (node (lf 123710025162911) (lf 1071971069651173384) (lf 123710025162911) (lf 123710025162911)) (node (lf 3252619) (lf 8191237171017337569328) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1053968763756265483) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1117012562409111624) (lf 48933166964805) (lf 48933166964805)) (node (lf 56631493189671) (lf 972891878117277708) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391789) (lf 8191327250706466537534) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 162730472685576) (lf 9150638988642703196188) (lf 162730472685576) (lf 162730472685576)) (node (lf 119311307530437) (lf 9150666047623862812768) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960527) (lf 7453376403172240179226) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731785) (lf 125351036780555) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 8043600165833586163756) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765570287955625000986) (lf 936833394015420424) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 8121147447) (lf 8191237165519779430438) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458903) (lf 1053958870366240852) (lf 12416458903) (lf 12416458903)) (node (lf 175926021685280) (lf 8412670160794827784246) (lf 175926021685280) (lf 175926021685280)) (node (lf 1585320401323098144) (lf 936830095748923404) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293453) (lf 1044953872617635888) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 981870486713860124) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 8043744303011894837332) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526567) (lf 936845489448812564) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506497) (lf 1044957172494745668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 1008906378532012072) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151174) (lf 792721503199559712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 882806692772347936) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1053936877918584839) (lf 1812111379) (lf 1812111379)) (node (lf 1515669) (lf 7896161321232462676012) (lf 1515669) (lf 1515669)) (node (lf 6510321755) (lf 7305703361494888349704) (lf 6510321755) (lf 6510321755)) (node (lf 1693419988264583256) (lf 828759099868315690) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878685320429716) (lf 1008926169741606923) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 7231871351402665394188) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326231) (lf 1071964475802632260) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 8855211860285916020764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495254456089477132) (lf 8855446078252865290324) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1117024664621465828) (lf 127557308678164) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457357) (lf 1071971074080358474) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 7896161312436369653788) (lf 11476983971) (lf 11476983971)) (node (lf 131956429430990) (lf 8486529212276024311894) (lf 131956429430990) (lf 131956429430990)) (node (lf 129207851638955) (lf 972878684648833046) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774698310208405636) (lf 774704900767711243) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 981902372551442472) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 936825697433911304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419117745) (lf 999913477223727136) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408787) (lf 116553870278663) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001999) (lf 8191237149027105013768) (lf 53332690001999) (lf 53332690001999)) (node (lf 7449862207) (lf 999900284157935664) (lf 7449862207) (lf 7449862207))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 981902372551442504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 936853185493450764) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8191237178713918963774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 9150566931048665137180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 8855464095949909688410) (lf 14430134467) (lf 14430134467)) (node (lf 892973) (lf 1044953870872805398) (lf 892973) (lf 892973))) (node (node (lf 1695883) (lf 1080949679992307723) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930391) (lf 6124994647185017716744) (lf 136904298930391) (lf 136904298930391)) (node (lf 13651122103079349665842) (lf 114361558679590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429642899) (lf 131950724382792) (lf 14429642899) (lf 14429642899)) (node (lf 499741) (lf 954863182198407222) (lf 499741) (lf 499741)) (node (lf 8265145767599913156766) (lf 1044957168468213768) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3482023) (lf 7969885249331675054128) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 1117019159478976523) (lf 121506840682637) (lf 121506840682637)) (node (lf 1477229061188665412) (lf 1080987063388209224) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13208400238163494748198) (lf 7231799298206673846292) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522861) (lf 936857587298123844) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 8855491123045232099428) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090855) (lf 7305658338692754096160) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715085) (lf 131950455947304) (lf 10805715085) (lf 10805715085)) (node (lf 7583703057) (lf 8633895976193365557292) (lf 7583703057) (lf 7583703057)) (node (lf 122610379350171) (lf 936836692550352904) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 8191246172719034187814) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 1117009263874179083) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 8781316788803793485836) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 882809992917844030) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 1053928081825529884) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173196812426) (lf 8634040113371674230868) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 135805189808295) (lf 972878684514615316) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 8781560015069509140550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672508940) (lf 116553870278696) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 135804653084887) (lf 101166881873968) (lf 135804653084887) (lf 135804653084887)) (node (lf 1657386792662171696) (lf 999900283084193824) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 8486457131592242069548) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321749) (lf 882806691161735176) (lf 6510321749) (lf 6510321749)) (node (lf 141303956185305) (lf 7969786166841337839658) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1035947767908483083) (lf 1269787) (lf 1269787)) (node (lf 5704851525) (lf 8855446061760190873654) (lf 5704851525) (lf 5704851525)) (node (lf 9445746397716005126304) (lf 6494019602851450667020) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277083) (lf 999907981276201030) (lf 3277083) (lf 3277083))) (node (node (lf 6509830173) (lf 7896026204447548293148) (lf 6509830173) (lf 6509830173)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 136355549880548) (lf 1044957169273520148) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391829) (lf 127557846040664) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 15369347235) (lf 8634031075386093895708) (lf 15369347235) (lf 15369347235)) (node (lf 1080987069898670224) (lf 8855473100950141190230) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1062978719843958954) (lf 7969849206241004863510) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647185) (lf 85766739034123) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1080981565829988392) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 5903624711100845686792) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445818464107209818288) (lf 8781623044573571514400) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1220741) (lf 117657073008712) (lf 1220741) (lf 1220741)) (node (lf 1107986675685179542) (lf 8855446056262632734764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087631) (lf 7969885227341442498568) (lf 6376087631) (lf 6376087631)) (node (lf 210014103650366) (lf 7305766433879904206896) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85835946946058649289785356) (lf 1053967664244621319) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151171) (lf 1053959967663112264) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241507) (lf 7969876222341210996748) (lf 15638241507) (lf 15638241507)) (node (lf 3457321) (lf 7969885257028256448574) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 9150593952646429409308) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043744303020015894674) (lf 8855491117547673960538) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177957) (lf 828759098794573850) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433759) (lf 100059182333963) (lf 1433759) (lf 1433759)) (node (lf 3288719405) (lf 1117018059967332392) (lf 3288719405) (lf 3288719405)) (node (lf 15101272277) (lf 7453160220494521352200) (lf 15101272277) (lf 15101272277)) (node (lf 16510632146) (lf 1071957877524906022) (lf 16510632146) (lf 16510632146))) (node (node (lf 118208171532435) (lf 1008922873824018516) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 1026920777310076982) (lf 516143) (lf 516143)) (node (lf 1004422578034032798) (lf 6124985642184786214924) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211529) (lf 7969903263730184568880) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 1117021358502264843) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6107521091) (lf 1080989262411497544) (lf 6107521091) (lf 6107521091)) (node (lf 128108608643239) (lf 7231871355800711905300) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359031) (lf 936859786321412164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 1026915279751708712) (lf 11611234467) (lf 11611234467)) (node (lf 972894631594852500) (lf 9150639029324633423974) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192058031) (lf 8781415878990712094752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 963864884029227052) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130743) (lf 1044946175365038118) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416360585) (lf 1008923970718318603) (lf 12416360585) (lf 12416360585)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7453178237092054122508) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 127556101013566) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 774704902646890524) (lf 12819112095) (lf 12819112095)) (node (lf 7315480589) (lf 8412697198885266473044) (lf 7315480589) (lf 7315480589)) (node (lf 9076843046387410583718) (lf 1044942875622146068) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 1071971073811923014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 3506557) (lf 614411) (lf 614411)) (node (lf 11068532865973856059404) (lf 125351037042728) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 122609976631495) (lf 127555160940592) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363561) (lf 936853186835628064) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945840594210685075) (lf 981884780365135879) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11437260579116744491030) (lf 8043744281021662281772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820701) (lf 972878683709308936) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315186360) (lf 8781541985277836836906) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671595675) (lf 1080983764853276683) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182403) (lf 9150611981338590085174) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 828759097855049740) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 118761215950936) (lf 3440925) (lf 3440925))) (node (node (lf 123705863954589) (lf 8486322014807327686684) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448523) (lf 8855491114249139077204) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535475754) (lf 828753600967917590) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359063) (lf 130857454665838) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p41144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440688080a6a1c30a74870518781ce440a8c2c7d70fcb21cc3f25103810a0aa406247d985ba03123aac0a7220604ba3a8c0a70ea21d5443888610e7a1f64037800707290f6604383d8a307019415580c4907720ec43c9181910e1c628bfc4030a7d45f617d8796a2f70bec894517981620b9a1eac3ff07a945de2b584188eb71d6c053517580b204ba8b9c5fb078d45c63a880a6a1cb439411c516f8252118242ec87910ba1ada8b6c69505cd1eee3a087baa217033c12582970f2d43c6191831c8f2f016488588150f2e08dc007800521e1442e02c87450eda442a880d101047545ae34a82e2a2d31da43ba50f9802a029c87c872a8f5320543d45167855e19b23efc7c50fbd1d4e3a980a6a2cb0abc34c51638ebe041a8b0d14b06a5457e06c82de8eef08443bb515d8e821d328adc0f102594566277842b0a26133a86dc06521b5095603e8254a2af450c8aac24d22a71e7c43551438d82450a8a8c335058a0d4a8a7c32305e142be857879c8e9f1ea440a874ea29b036414582dea237020406c828b2235452e43387caa2930aac12151478dda4516386886510f221da3cfc8550f3d436e15590daa2871b2437651418bce176a89fc887101321e4404513d85a60d3289dc7690f4d219e43488668eb31d6405348039006208444647f790f21fda89cc11b05e144de36985190e39220e4428883216d1d7e3af88730e7d44d620280c4a267104429d50ff81aa43fa898c05d0eae1e54053865304791e9605390f90f491e8e43887a2a25f155c249512d841e16c411e479390c21e4a895c78b0e8321843a0512580ba092c892512980b6029c8818134a24f021c1ea5125807201b23a5c8730e951ee63dc82d8a06f1adc386903710b5448e88f871ca2431b0485b911f8e1a40dc441473b904a1cec441871ca23b407c412511b809a024a888c07d00ba083c88882570f22446643987a4a20344043c9511780ba444287fc0810086024a3c7c043008a0702399c64916591ca63c787970e521ccc39e87dd21fd44563aa80a6a1ff43fc038511390c21f62888c20f0471443e1ac846d073944360788730a21701b4001812ca213011c82d5107810e0ffc0625105a206029a398c731014d1da64308768a2071da4880c8610ea91cc639887568f7b1ccc3de50ff800e0e5a3b2c8710ec9437e03680a721be1cf23bbc2b700ca0c1c121476b908e1dda398c7310ed604b2877d0ef0f1d43f60e7812ca1f721c43c7477390e61dca3eac8710fa943e64398752a1ef1e1c0fd50f5815a0b7a879c76b108e1e52878c12d00da1d94877c8710e7943b6439875ea1d71ccc3cb50e9910e439e43c883aa1cb1e5c05387330eb1438e3a6872f8e5e1d8408350e1841e08da3dcc0a70f72437e4388750a1bb019415b90db8422090a86cc3250dfd435e03282b70422091286ac88b10a719d439bc73710a54086364871b20421baa869c0492089408e3649022a1a312cc380421984321afa867c13d063d42de364871c8e6b080c0e146d790ce1cd43e5834c88df1b5c1c9846e8a971c342a590b710ed433636f90cb864a1c0239cc81f0e721f3c1a750a38e42428a864d0710065431e1698b26a18b084c026822aa1871b5438e50c1823642f23dfc8850f7d42fe08090bd86520bc285dc54721731fdc85bc879103542d621684b521671434858c11d08b942be39a87caa15b10d425a850502461172855c12305e1217e42f86b68ff321a43fc50a980a208aa853c7f5100f221440350a5900e221443150a38bd21bf2850c0e305bd1ffe44287fe8cf719ec38a509f84360ad4135509d856209aa84dc4bd0e461bf284cc6eb212f151c210c86710d2207220bc4170162108284ac6d5067a0c02849c6c5093a10942225091803600bc1c2508f84260cca846c32f0666021410982b304d5422e243847f01fd414e1b39052a113021c203836707b1421e3918704a10b1c8c39285f6a10702b4058853aa103019c1d386e1074941fe3ed907d908e1daa83dc3a70b7b16f42e386bea0f302dc05e8032a0ef18b483ac6c30b3a41ce386882910d221ea838c2150d7d123e370848f00ce101c1d3506f80ce101c1d2506d8d321a8c157906b88220312834c0f7087d419e36d8702a0cb0d8c1b286bea0c714542a55061815602e4105505f8806107a82ec0bf0415037e2fb85f10db61afa03ac06101be01d282dc06100e9416607182e6a0af043c10e8032a0ab0abc3355053810e101c1e84495892a1aec24750518ade159c38a504f8aba41362a98714a09702b429d50498922123c3709046a083021c1b09040a08f100429cc06706be0e9a29ac539018214d2822c06101c201d2821c1e10abe100c29d504187fe0f4281fc401074940f6386834d10ee21e43e4503b84520884019503989e60f0c31484cd0e1a201c81bc88510e940d631483c30c0140ce36086ed0b3640c6432882790f2209a817c4f30c6e40b613c902b8e1a1ecc42a887ca0531aec0f181e50639409e27983c309a5409627784cea0471bb438d902190c6407e4428882a03b1aec80dc723064e40662618700a02f03f40c750158d8212b437846ef8d821b3c3775013866a2bea808c33513dd403e21884330065403631882cd0cf1402e277851308561332804d009167212b45ad50098946129459e5007859a18c413c500584660932375c6c10dd5) (q (ReplayFast.packedGroup 6 0x452e8a5834ea50f081c0ff80c4a50b1c54930c62324c14a0e166827ca4ff01ec03f84ed0a06142493f528180f601fc286850724ff25dc92e894aa4fb0cec1a7527b84c6186a93cc4ed0e2949de3c2870ca4eb4514375527384c60cb2938c21304d549be03f807907d549b603f807d24bd49ae433883ca4d301ec03c833724cf07dc0d15265a2b2202c931c8670dd5498603f807d0c7e18e44ce89af24bf1604301525d884e134a92dc7ef0f01496602e87dd222643ac92bd115001608e292ac35f0749494e0278094a41703949055251872e463c038524f83c203948ca524d80b611b4439907f02691d2601e805b0196492c43887650e91492e0cc808ca493163430c52478a16070a922c03b07620e5c921d18f00dd49067968f37076a3ca2796c3b107663cb291fc2ad22d948f61578689080a199a91dc4dd202d15e62c686688ae715e438885728f1302343c481fa8093012482d523983aa0bec0965237886a140c29384e2a46b0d7c24391e8a3e318ec8f852338ad21c52918c1ed0a7946fe2ca91bea45f3fac1fc8fd0a45b17342e986bea45702040e052298a1a1c52913c36b06d21afa3d2c07d053e1e92912c1b7012946660259198a44741941c2522188020e9a423c8471016133289dd13b04b5487e15690a0a43b109c266520181b248028b6c0e722d945d614e9174a4371a4c38a52198d261bdc2fb52178096025a87bc76521ed48562c385aaa4270abc16f519d80c6467234bc69508351a3e34b868f0e2948460618418a41f038c20c841b0d1e4142906d0510831482e2af820aa40301349005209802e0252903c04b0129481617983448e5f05e43978774a4070ab40f69196a4030a2c04b506b83da41aa8ffc66b0cd247f62c6861ea3f70d5c1ca51f98cb203128fbc0f302851e263a58788a3eb41941c451c988224722835c2bb20d547ce2068487075547c62c3861ea3df43b408451ed8c72187a8f5d12b03f547a620683a4a3cf167c35f51cfa39e041a8f2c03700d9478e09790f30479477e8ee91dea3c3100420c51df81ae106a8eec6910d161c528edc28f0e29476606d81b90129475e1af8384a3ab00c41c351d3a0e208aa8e8c12f239f1d943ae51cd88da04d28e5c82121ed472615d866aa38f04bc8b4817aa2eb083c8ba51c588ca16b41d651a3881e14e28ccc1b501ae02528bac7a304b545ce3e8870ca2e341cc2cc513181ae025a896c5a70711444606d8096a21f1c343e8834ea21701341478096a2030aec1a250e58322025283dc4f31089415e43d881f0a8d40460728418a00f0174872488580ba4402440c2a5226121fe033907a8e53017c394448f891e124243ec11f20ad21e603f917290ef017c896487387ea443a438c1c9234521a6033919890c307248ba485f8392442a42ac29d222101c602c807080db0164036406f80b201ba039c05900e505e603d8178846f017411b425780fa095a0bdc07b02f505f603d817c8733017c1cc439780be0e5a046c07901190e5602f8394873b017c1ce439b80be0e6a11ec05d047908e602e82388477017411d413580b604d2097c05b025d04c602d81308267016c099412d80b604b2224c6c508911136362844c88971b1422544478d8a111a12dc07d04b50f1e03f83c68ddb1b0437646f18d821bc2222c6c50889096603e825890970cdc8084849866a401a2cec6c30b39166636185988b371b0c2cd484790d2217a41ac8691069200643488008f8721a43e1479d90d21e72414c8691051211643c88768fd721e43f547af90f21eba3bec8790ef9005643080148ec321843b0482190e245c23e9c87110891f463e987d08f6f1f4c3db47a18fa61e823c2c7d30f09207e410881e901f208440747fd90421ff23f8c8210fe11e0e4108782907f215441f483790aa20da3f7c8550fdd1f8e42a87e29057215441546b7910a1ada41cc885107120c644288308f8b1f1442548178f8a205a40ac8151091204e4238812900b211c402478d908e1e32395c8730e551c36440870c90f721fc386487790ee1c3243ac8750e19216e43e870c8e5b21ec38646b790b61ada00ac72d00291cae3958014a1c3017487050fd81e2016c87e51c1838e47028a4c0652291434636e90d0a13f021484f509d810a427281fc067207d0f4604383d08137020404d40978102025a121c06504850f4e04383d287af021c1eb424780ca091a122c06504890926032824884d7021413543a780ce0e9a0a1c0630285025604080948127020404940998102026280bc083202d063e041818e8753019c1d443ab80ce0eaa1d2c0670749428e36d90a2a0df0d9c8374075808e01d28e1c0e12211470603d80ef032605e28dfc593006546f601c912581a2458c89247b390aa1eca8ddc0d1224946e636e86fca36f02bc335515b83a2017417d915aa36b169c1c351b38ad6107a8d8c5650ada1c521d6c067075946be29d853d235b10d427451ab8c7a0a428d4c0e50835469e28c8afea34b051c17847e78f8a1f9a3b8c8710ee1468e076812ca343020c0f39196a33f03d4019519d83ba03128cdc21104551e963d2825a8eaf0ad433640a78eae029a8ccc0e7080203128cbc0e7232b100c0624763908e1d8a8c9c1d522f9464603e9128a31f1f5439e518d8ee61f5a1eac08707a9462e232853ea31319bc20d517386b245ca811c6c12045) (ReplayFast.packedGroup 6 0x49b62b68329136d234e4958fe90ada26dc03c807d24da1bf42f589b311a618c4164827d0f5a20e495c526d92563fa41c586bb0c6e1c5422d92bf129620fc8d4c6c509fa216a7f4c509203a252a7e0c8291079242e80e856d136e188c318890a9df7424c38086dd12c936ae36284f7094e367e942844c87cf18d403c807d04fd0e2e13d83e7259a0e2a3f9c63f0d450fa693692b307d10e2e13d83e71b3e11641b9807f00f20fb43f487f310721e141c5837f133a49b44d78dab11da18f477d4dab820201ec03c8daa87170dcc03c807f04f60f9c6cf83ed0fe61e1422c8053070e0e2c77d4dab9b560ce49544efb8e2a15b44db8723132249a49544dab834a4aa26cfc4590ada26dc311862f121726cc3f6c7210e290f9e13d805306e60404495807f00f2252c1c284fd06c20f9c03d807f0fda1fa43fc88072126113492e8965094e25dc91b8990871701fc03c8623257e4acc1f6427b9256242c4a591a9132213dc13d8d9f25b60e0e1c1801f0715367e13d892b1216252c8d48991094e40742b689b700f2367c97d87150e42105c6d74d9f9256242c4a591a91322129c80e856d136e01fc38a8721082e3fa213dc92b1216252c1bb892b1216252c8d4899104f6129c80e856d136e01e403e8d9f1df60a2438a8721082e3f0a13dc92b1216252c8d48991094e13dc80e86c50ada26dc03f807d11da09ec4ce837b0c6a36ac7e08efb25fa1c5439089b3066a4c0e166930190b64bfe39b8678a5fb01fc03c860f135e0f9c959926c84f724ac485894b2352264447684f7203a4b6c97e827b1b5616aa13dc56d136e01e403e85eb1366234c31882c90cf209ec3d7884ea5fb15b44db807f00fa15f42c38715135e1c8431586031366210c3db88489b570154495890b129646a44c884a700fe01e41c283611b5644447f452fb809e4be61b08384a35324ac485894b203a15b44db872323521c52942c7fd10f546a6495890b1296407403f807b250a49744bb84fd0ada26dc39180790c460ddc1f687ed0fd21fe441c909324c2259429392370ae215d41ff91a8a5ef0cd442d52f58e461c52942c90b1296407436284fd101a20fc407856d136e1c8c03f807d250a26cc95e8715135e188c31e887b25e70cd447652858ada26dc3919284a4ff4ae44ce501d8ada26dc38884ed203a264493f880b0ff20ddc84989650dba4a061948700a03b13b403f8079203a4a04459837707ce1fcc3c29268a03b13b403f8079101a1fbc1bb83e6921715b44db807b00fe01e4977897712161c4c276850913224a9c40687ef07d60f9c31486330c5e0dcc4d7899d1366161c2f585aa92174bbc4bb845d085a4b844b2880f10121b4c28e888d10364bcc38e890b132213bc2a3490b8ada26dc80e833d12154bce369856d136e12844c8901d12160cf438e52f189de1522977c505085e11722b6c56d252f21948a1456d8ada26748739297135e4bb6313926ca52f15b44ce8633252e4bb44c88725101249fc8739284a5db13e4404877d0d8201ec03f8845254e25dc19a88ed24d222cc975c26325d3061419952978fd615b44ce89b30c5a4a5c276926ea5c71fdc41385990d62111294bc56d133a26cc31687eb252e01fc03c92e312964b9e27e837d07d94b8e40487eb00fe01e4970846106e60fa2970c07b00fe108c217842d12ee259426ac51d09a94af631292bca5734afc38a52a5885e11822b6d14310ca439c95f8809254a264493f9297257213cc28084fd12ee22cc4a5842f08ba061438a856d03794afe03f807d0c4618fc31d92bf13654ae68a1886510124a944c8927f10ce1b0495c872d066a4b82952d14310ca20243f59297254a252c971837712554b960c281c0a5c74a5c8a188650fd62024952894b09ee01fc03c83ed0c6e4b8611288eca54b01ec03f807909f24a9495389770a0a11841b983e6a5bf04f43728496a5bb1b9418e52db80fe01f4311863f0c7626cc4d7926f25664af222fc42d08bd4b6619e8302a5af216c41f8602a5ab1af42d5805506c60e12968c42d08b94a5e94b92d125a713f44a552d1a52e4b3609492c58a0222ca94bc10100f601e494b8709258a069496652cf8dca04f418e52c5a5861dfa94bd2cf252e25dc08086c100f601fc03c887510f6201c3c1925d034a4b12964c72d2587219c8a152bb86724b3294bd2c325764a5c4c8810125924b3e19b92cd823622ca965c26306654b26360887b0f06140c03d8079034a22cc95a81852242144427252c790ce1bb2962c8b30252252a961c1010d92108c21784351296259424f92c1a546111a95fc9af257b192430052bb8c464a5c4c88503257318bc4d987250e294ade2c38618a56b0cec94dc185065d4a5e091894b0952040494881010246252c25492b1254225dc03f80790a8e144494d88650efa1fac94b870907d54a5e03d8079252d4a6e091929b12954ace41c87e8a5634a844bb8423086a111c4b292af8fee4ab628c92ab9036151a954c11d11654a9e28a84d0a54b01ec03f8423085e134c4bb52a38ffa21b437552a180f601fc92e842710164a7e3fc8446a53b0cec1975297834a4a5a94dc4a90de14a6643286eaa52f22cc94ac507252706142725291903620743fb8867088e1ab4375528f8c5e0faa946c58b0b1200ca934c4fb24d14a2e41c88748fb30b6c3ec525d89e24972944c6cd0dd6))) (q (ReplayFast.packedGroup 6 0x20fc2fe53d7907e20329eac065048a00a406253d390ca209c2cc53d1885a4f3e37286bea78f18cc9e353cd88620e1a9e5c37b264d4f262858576a78f0de42cc53c583be4c1a9e1c6250a2a4f0c35886ad107720ec2fe53c38a2a189417493b698db13dc63653c18e26485e0df921703794efe2bf86330b320f949dec7f110594be62d5805525f14eee42d87ef07dd4ee6372848ca76f13bc28a84cca76b18d419a82c505014ece19e932aa76312fc97753af809e026a8fec087010a47f29d6cf6f1a0a0ec47bd53ab99b63ac41d88eb2a75320bc3d0824ca74f19342da4851905221429d2c0870106141c2734d599ab20f6c71153a38db61bfa9d0c681083d4e7e9858548a73b12dc9b3539ba03e1c6a9ccc7fd08894e5e31f8714a72b187c31086390cd54e4e323871aa723195c34d538f908a4e3643286f0a7171c4c14853898102020c286812903814e1e28484b125a10efe40a875887770eec1df90f8816702dc059808701064dac29e84e6a28f1b048a353858b02166a9c1c3c309994e062138446a6fb021c041850526f94dfe1e18602a6fb10bc274537b8bd61bf22ddc5bb0d7d4de642d93778e6e19ca9bac83f0bfd4dce14880b501520b9a9b8d28b0bfd3a961198ea4a3ff47fc30e536fa23e1c6a429c85310b54db628a84cea6d7021c04191aca6d30204041850b040a06fa9b3c6dd0e0135860cc81931ac14d9639b885aa53f4a7c3965363a50a11129b0c6c124e939166eb8e45032e36429afc2b1042e09129aec2ab269d4d6e0278096951f2a3c1bc8a76a6b318ac3268845110e4cfa9abc21b0d7d4d5635f821b06654d4e80584a30a26202440d8548a6a301f414a8758a69f0844122534d8a7a02b420e518587e60d641ce9185078d4d2e2ad853ca6930fdc1ac85b107394d1e2d8839aa68b03c43aa534380fe0fd441053418bf209aa99fc6d10e354cf607181df01894cee34a82e0a673103c1d553378d2a4cd6200841aa66718b480e48839106218a998c58120654cbe2ce932da0621bb2995c335069d4ca621b848506d61afa357c0630d5d4a4e21a9292a163142c258842d21614c9e2c08598a64b01548fa5323a60e03140418332a6430df41bb8924a63f1b048a2c6ef066a451298ec335059a40f298dc67526331cdc43553178ff220f298ad24307294c4e89f84cea6230f4431046af80ce1252182c0e501ae353a17fc2ff0d5e0c126e2c297053637123a7c20f011a1d3c12a530f855a0b7a986c2ad068945768ae808ca617207c43d53098abe1062983c08505660312982c2b704854bf628381c08ebf0ed4221875f00dd4bde07680f11a751d7e3af81088eab016c3aa417981da065c0e7817922d204ba979c27125c3083c12a52db80aa00ca969c58f259b1b8c35f52c5816202bc33452bf83c603e40a152bb881a0eaa1f4c40707d144160e4910502654ae62ff92b186764aae129832c85d3203c446880d107e19242fe86ab0e310b8617480af05c14aa628f864f0e314a863258674a4ff407c38c526d8986421a930c2331d5d40762bf859a9fd3109424d8446906316d4418882498db10946364daf8a9236ae40f888c98db126c89b84470ff22222635c4c30a1615d24dbc5090e292646284845a92cb1b7c2f588b38e421bfa1c5c6490e3509ee1c5827a904720443c2856da17e06921c5c56d136e26441c588b324d21264635856d136e1e1441184bb12ca14642a34c6b87164b124bbc50b25e90e2e13d838b12ee15b44db8c6b1323130c4c84c6b893201ec03f89b389de14544ced2a712972024955438b82360e2a495c2b3068923b629483d291a710bc22d438b8ada26dc1c588d3132213dc4a584c125dd234e1c5856d136e26bc969438b8a0e15b44db838b13661c8438a86230c8218fc93088ed133a20fc19a86c310b50e2e28388d30e2a0e2c97248d391a624aa4d7c4bd25dd24ae311926e91a7188c03f807d0fd21fbc41c92bd257e26bc4ce863d0d864bdc476438b8a0e15b44db807f00fa1c8c4c8862f24de1fa441c92bd135e06142b689b707161c841f3c6390e290e2e4d9854100f601fc03c862f07d61fc41c5887b18da31ac1ff80db08390e2e96592f284f715b44db807f00fa24ac13d810107ce1c8c390899113660e2c4a584f7094e4ac4469881b0fee439c223844d257a10941bd89af12ca26742c3890b8dba1afa469c56d136e0f9c39189910716252c27b827b020224ac25392a112ee4ac438880790a9e151c0fb85110a3222cc27284e312ca06bc36e8daf091a0ffc1f4c367074d0e2e495856d136e0f9c39189910e220e2c22d842f085a4b844bb8965101213bc28a84a125550f9e13d8101125601ec03f807907d226441f384ed203a252c2868505116625dc953880d10221fbc3c283eb0e1206921f3c38b0ada26dc1f388ed11a6252c22d86bb0dfa1c5432186410be1234e1f4899107ce23b41c5892b094e1c543218641082e26741bc8fc287cf234c1f489910716242c4a583e7133a1c5427c92da9217234c1f4899104f6040449586c5121613dc6d5885b06f620fc93f48d3a57609ea1f4c3e911da0cd446943e992563fa41f4899d1df7190c38a43e992563fa403f80790e2a188c31e89af06f20fa2469c92b1fd20e2c2b689b711a62674361863507ce252c27e837b24da4a1477d43e788b64b8440687b307cd) (q (ReplayFast.packedGroup 6 0x17841ad80bd01560184012801719c6377422a816308ae0e242f2841f19f911562f0835b1b8a19ec6ee8ce3017a02ac0308de519ee33f420f85e513120dec22a893e9bcb0d6c0b1867a9bbb338c03081631a05338e23780bd0156019c012801719c6058ca208f8308ae107c26294310711338e67184572259338e1d880bd0156019c671841f1a6b058ca1e4ce380ce01944658163287a3ac434a94348cf719ec6714d158dd649fc4314ce38bc211bc4cb80bd01560194030893f095637746718cc91a2a0dec6948d331312107c9d085e51a6a263a6eec5e108de265c49f84ab1b8a009400b8385076202f405580651f9a3f0c766841f0d2a37747964dc58bc211bc4cb835b017a02ac033806500c219ec49f84ab1b8a347c76a8fd91fc6107c34a8ddd1e6d37160b194329b831b94190467b82460d6a1aec06700ca3b4a1adc06706b63784030806706b63794031835d0bc20d6c33d806100ce32a40328dc1017a02ac20f86951bba373233dc0671bcd0d6e05e80ab06b60ecc33d8df51bde37dc2ab84188cf70d6c33d899b1b8a37b26eec24b119537161d883b31bb237ac05e80b9285244b233dc35b07620ecc6e2867b1bb237ac25f912c9b8b37cc6ee8caf804a005c35bc4bf070919ee030806306bb155c2af816c86b7018465885e100c232bc33d835d194a0d6c655435d80c601846e284b902d90d6e232806100ca328403380632742244c6598c9f0b62059c4c786e10bc61af424942fd804a005c9c3838485f316c4152911522260e74008835d06b644a417e82f90dd61adc4314dc58abe32aa33dc061195e018c64e8ca50bc219ec64f8167195a11ac655855f12b919ee0308caf00c607c40b6867b0aae32aa33dc061283232ba2f0c0bd015601842a085e10cf61064655491380c6018464e81c9017a02ac20f80651942019c65480570d2a4e846518cb31b8a034c1fd85b112260e7400680110ea9244e3ed911320fa4454004812e8cf7244c2a085e100ce018433d8cf902c6347a489c54108de178405e80b900ce01940318061093212b425384a1289225544b589b5092a504429d86e525de244c33d8cdf0466236aa2bc5810c4e166aa2ac6bd0d72124a22ac45523b919ee2f0899b08de02f405d806500c23384a2a8d291a5a12b42539449075e25544da8d1308b216c4697866b0cfe19eaa2ac06128a7058c67e5451817602ac34685f70c860b8aa27c0bd0156477420f544d8fca1e42a25c57f0b3150e6151917c8bc317841779438a89312b425384a112d6255437094108bc302f40559449083237ba2eec5e10d721772a24c0bd0156019ca2484191bc1512601280170762266c8da8dd8a12f236c37884f9212d511e69e81c91a71511601b90dea87302f4055943908323752a1cd43902ba02f4055944508323dfaa22c067017a02ac1d984191ee5510e7c4943f87663de2a1cc06300c205cca1c846f098a115ca1f54419eda0ec47bc543f80ce266ca1ecf7328770ec47b35439896a50cc1d8899b286f3d9c8968f82a86b092c786512d804a005c896543380ce266c7b94d5d9aba38e40cb8d669abb06640c98d5ca863179437093fea85f1b2438c542d85f60a8c882542b89be14eaa14c4b50a79509e01280170c7e0e1a227c44f098945be286916ea68b073c9a24cc9804a005c1c24c8fa84e323c0cb8cc8a84f06640c98c8c91271d5425a8892a84b0a9414b8d050d0633aaa11c7f71036508627b8548a17342e4226525180260014928541f83e205aaa0ec63f0b55506e31a859ca83302f405c853ca81f0724410496992d217a4a075417884a111247dc6df064a23eaa0ac2d306a549161ab9244a8270b4c4b44d3580ce018469a85b11a3d1eee3dd82d8a823019c031842d0925400e800916d1e9911be194846f00c2400c680846f2006018c03384951f0e3ddc70c83b308d62472a07c96311fa08cc4635003817a02e403380630a7a14ec36e84350925266e05e894981561062484c24b1e2d15e67f285b1200511be25d846f0df602f405c80650a7a3aec2378579017202f429e86fb00ce3e049d08f770b623e3a2bcc46f0df602f405c84c1097614f405e80ab004a005c7c0841f0bd217ac494894913360e241bd8f6a88df0ca425d84c10932503c2bc941108de2422a08d40f017202f425d853d01760d1419e8f5c8af302f405d806700ca1b6c37f85df0bc21c842bc540f80ca018c36f831ea81b0cf4861940b869a50263e8888ea80f141c0c281bca80b14341c2540385060b7aa00c5070e29240e11282de91f70194031831e88df23e448188fd08de23ea9ffc06700ca4ff62c285de88df13dc212846f0a8e1ffc40c53a1817a02ac9d053fb817a009426c83d0a7f30a5c80347298e5208e29fbc357075e0e529fac2a504714fce20783a6a7e3172c9a753ef9cd2092c72c53ed816202bc33653eb86c20f429f4c29b019a44529f3c21904854f96265817ca7c701f403d8ce927c30cac66753df839e03c409a53dd80b6075c3ac53db886e471e1b786be90ab02ac054836100a600ca3d5c4df20a51a8614e823c8d3b1a7438786a085ab075409a42cf839e03c40c991c6858f035482d425780fe17ec1078257200e08e442a8799059e1f1432a4257858e095c3d591190f8a1d4c16a8654858f0b2416383bf877e1952308c40b0c220dbc1e953d990b6) (ReplayFast.packedGroup 6 0xe742d685b11b9634126fbc569017a02ac6fb841aa8270d6c28881f106ba1a44a18941300c232cc8018cb0a867019c03286e10bbd250e05e80ab083618fc4a154318ac647aaa13c06300c23302a09c69106ba1c542b491eb82c632aa801c70f0e2637142bb4fe382c632c26e5c6810cd525260318061198225246634ce58d220d74032806119c233944a4c5630ad2371438a469186ba372c34889491f7715a42b18714929302f44a486918d220d740338f7302c637826f3c2fb10bd377e8f5806c9bb31b8424b4dcb8d22372c65980671bc237146f34dcb9bde02f40558067287a34d4a204dbf8ad6266a6dbc5850b551a461ad835d1bde0ec46ef869102c636fa348c0631b6e11b43484dbf9b7e377c1d88def06b602f4055806700ca018ca1e8e111d62106c65186951e1936fe6ef83b11bde0d741ad80bd0156019c232869102c612e420c943c8d230fe405e80ab00ca018c02b8dd91b6e36fc4cd841b0d22075c2b186951bee372c6a48079194d3e7e2b191dc9bbf0ec46f7835d00ce51040b18dde9bdf0d7405e80ab004a005c1c284571bb637bc25f84189d2b1cdc3e886750e120d326f5d4511bcb486c6f64de382ce070a6edc025002e46d26ebc6831bd932ce0b1835c8b67192c2d94cad80ce018c35e86b9092d3286325833d267d258e4cd8563232648ca3cbc025002e1166229838486bb02f40558025002e0d743cb896308b232841c285090831328603380611313262467c83b51ec526261d983af19ed11664b1835d00ce01846eb8cff1eea11641d88f6892c70d6c28886af06ba26242848025002e0e1465082ef12c532861948e95127612ac4b5498993361e5a4b1c06700c232b46f183b11bb50d761ae87979daa0bbc6f5435d817a02ac03189630f2e0ecc1ae89891c6d0d761ad835d12c61e5c1d98ca10a221abc6f28ca31e9d328605e80ab00ca26247754797817a02ac03380650f2e262476c4797817a02ac03380630f2e2624716479786ba258c05e80ab00ce1e5c92091930e2a3cec348841a8f2f0a5c4b1824b01a20d6c0eb85110d5e1e5c8be82f31942019c7cf80bb01720d12653c0d104960a5c41087550e7a000c0364ca388da092c4634ca188d2231a4b1c06700c601844b18cf919fe0ebc6818cf723263eeca27496393360d6c4b185111fc21c940ad857492c70d741ad85110d5e019c0318061194632a464e8cad08da0ebc6588ca712c6504c463496380c2019465080671952009400b8681070e32cc2f289629f9b02f4055841f12ba19bc256896b064e25a21aec0bb00c20d746f58fcd22da32c27e6c35d1bd602ec7e683b322da37d27e6cdeb0176019c8b68de69bd7019c6558de1076637aa655c0611955258e2d8896286bb02f4055806700c601841ae8ed51fc633e467f83af0d1e33dc7e6841e9fc73b5405e80ab00ce018c03094430d2a107c7f18f75076a3f347b14fe39daa018c03083b107663da47e6d1931f7741440b94ed580ce3b547b983b31efd0d761ad806706ba34dc6f686931fba3cde03084551a5934de05d80ab0d1e0b9a33dcfbb076a3f8a2aec3b107663f321aec51100ce1c540ad8575133637b4a13868d1fba0d7422ac3b31fed0d7679b80611a510d6e1ad84550cf634dc2ae83b10766400c1ae527f817a02ac34b8fcca00711647e585531f850d7669b855d06b6115433d835c9f2f083c803435d86ba3e5c1d983b1017a02ac38a919313123f327cbc3b31f2e3dfa2aec35b08aa19ec69b835d00ce157480183b51f6e49fc7b9500380ce3f622aec67b00ce15748018fe2a8530a7488b455d9a6e0ed422a835b0cf615742a9835d00ce400c7dd94118e2a464e05e80ab284e106a801cd3708aa0d6c33d855d0aa637927f0c0bd0156106a74ac4a5093a25522aec0bd0156019c7f083b51f723f947ed845913110d7605d80670e4a0d7474a90030aba3ce48b68fe4a007019c6f68f349d2b1c9405d83b31d2a15746f68f449d2b400c7fa435d8e4a02f4055806506ba0ecc8c98e9508363fd274ac0bb0172018c2b0855d1d2a38c442f82f305f60d147d451939dd21574771435d80ce01948c98ed70aba0d728c9c2970496504406891930e464c8446d541180ce018c715855d1c5134de1ad8d3705de3b52990c883228549fe22c8f9782b615ea76ac06119f934de22a835b0cf634dc76a80ab017a106c7cb80ab017a106ca13904e9f2f3cbc79bc06700c2346669183af1a313cbe2a991dc9dab02ac05e841b0aa601848ee8d329bef005c8888df38c821c5269bc06700c234c469083af1a2e34dc22cc025002e11641c24d3780c234dc6958de5817a02ac4c4467b88aa0d6c030867b1bca155c0b18d009bdb02ec05582e69bcb19ec030945306b5377669283db192d250e99083791285263e27893808cf711541ad898f0cf5371605e80ab1a6b1a2c20d498f87620dcc0338d350aae263a69ac0671a6919ee22a835b0cf6155c0b184bf286d263e0b18f768cf719ec2b184bf131d338e7cb923f1e5d263e05e80ab19923f3c4c4d1dd083519ee0b18f808bc33d9c2ab8f6a88ab0d6c2f0846f132e371433d849908aa263c1c986cb12ba1bac43287f713120ec424c84b5127e113427f811b1159262633d835b02c61784237899708aa263c33d84990d961bac431901f1b8a01940308cdb0b621c6222ac67b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x33440cb80951931008e03080230a2e33f22f0c33b264106de8c980bd0156106420d872519561c52011c0bd0156019c01180cf036e510c7c191771cf106de01180cf01a203240db8f131afe1e8c73041b7817a02ac34b80671daa50f43cb8ded0d1a486a011c35b00ce019400b8023036e178476a943d1d6e3e0c8dd8f13225a169c229822b051a486438a45e186b606dc00a83b10176019c03285e128823ac48dd916d1e1917860128017236a02f40558067004a005ca2186b7083106de05e80ab00ce06dca218f8322ee33320dbc73d0eca1cfc00a835b00c606dc66685171daa385407685e10ab60b647c045e186b6018c70a80ed21da00e40128017070a1104084819120c1145e66680bd015645dc030835b0202110e031817085b3075c236812e836f1cf43b2801507620ecc1ad80631ed23d9c70880ed036e15ac2f08e6f08da21820dbc015076201947588f670e8a1ef439e87d321f602f405d80ab00ce0184011841f274219bc34a93ad1e1a0fec2d8829b04960b6488b865504da4d0477c4015836e019c00a84431b7e3dca221c35b00c606dc030810102e106de00a81b700ce009400b851708861d3c8da8f3a8e9f1d3c221801506b6228c0db4cdf8e7e43b40558025002e02541c2819119cd228e45180d1020202f4055806700ca015c6ed8fdd1a3e3b647ea829723761cf49848cdf1fc9347e012801720824bbc1c24d07a3761cfc876810a99bf075c9a1410ba25a110408548a380ce018c6ed8e2c8f4702f40558017244a477a3a7c167002904b60eb812c888700540db80670886059c33d4443802a06dc033874f02ce110a3b0c2cd066a0d4a3a7c0bd015634d405e80ab2419145e03380bd0a2e483c7ee4517817645b40b38067004a005c8da84439fb20ed47db4015836e0d6c03385170886399400a837585160dd2348c8a308310dd60558017012d00560338d6700c637ec0768039017602ac16f826d0506397403280671cae083c14e807900ae009400b82550f4e00541ba8e91236a3a0a221c35b00ce018c28b8dfb01da019472b81b723760a5c39e87a30eca48e473e86910886359c6ae832b25e63972221c35b036e145c221869180ce018c6fd80ed00ca46f472b451780ce018c3b08cdf0e9e145c0e48e288a2f06dc1ad80cf0072019c03280631da638a479a80ed2376092c14b873d1bbe1d942a088610d223f64448851699cf1104084474f99be1d840db835b00ce02ec05582e71fba01940338ed30d063f7c152874e99cb1bec6f5474f80ce019476980cf007202ec05582df04da0a2c1418da50e9e3bf228bc1c901da033c01c80570e7a1cfc3a18765104243b43c68861021207ec23284410a82145c23784c499bf1d840db835b019e02ac0338063002e06440cc81931c52369472881c9012609b488d806300ce38a40328ed31e6a337c8dd824b22fa1cf47ce87a306564b8477e4cdf80ce0a5c151829d1e3e0cac7794ccd86b60404659c06300c205aa64ec55702d91d8605e80ab0ec210624aac2a5053a3bfa3b0c35b0ec20184080806302da228e2b18df68ec30d6c080806300c2491c3b0816d093212fc25c84c31146229c45c86cd0dd621ac3f18377076d244e05d80ab05bd1d8605c81910042019c1ad81b7088635740c78503033204043b091931b360ed46d38da90aae400a3b0c06300c21c542b4816c888706440559208836f019c030835b00c633e465e80ed193a06dc68f844319aa072409787690f16244c68e856312aa032c3b049558ac61504030806700c632f40e481fb03321d866fb8c928e9b01f4107872a8887019c03081b702ce347a0dbc06100ce009400b81b70882110c1c28d0e836f018403380630932040405c8021127e1d3464981b7199a063c0d5816c836f01840338101127e1d3464980ab002e0254030806700c632f407681cf025e1d9c87687730e9a324c24c8101017a0644084817b0082343c9f58d1b099634840b680ab221602f405c81b70e2a158429d474d80c2019c0318cbd01da1d3466681cf23a232ca3a6c03d00c2019c0318cbd01da019466f80bb017200840c7819102121d743b087650e9a48e40978d07013a0724195808d19aa339c1368271214233ba49fc49900ce018c977893b092a1444293846f127e12b44aa4c9d80c2019c64e8d1c996700f40cb81089957009400b85090709327664e806700c2348a64ecfe106b6244c0808f9f193a32960308c9f80c605b264ec06100ce018c65e855f0ad634842348d1e922702f4055841900c2019c68e469188d20d7625084a508de265a1adc06700c20d6c1ae869119ca32ac652891302c632a2489c91300c23f8a489c06300c2059c0b18c9d193e11b44894ca5817a33940558cab083e1a446f7835b00ce0194031806100ae005c6528cf919b632e467b83f91a06075c236835727421a549d68ceb0b620e743ef9413192247648ee4cab8d22018467e8691196632aa8f5c06119ad372e0308d2c99cb1a441ae835b19ca372c03091eb0ad633642b494310e2a144480154258d1a4162a09c079052e03343ad4dcb99ca1a441ae806119a615ac67e4ce599ca1a446f7835d06b6019c03081cd282633e467b83f91a060d5c67e85631b9650946fb8c90a84b02f4055806100ae01e4065875b284a106a6e5c06100ce33e40318cb908da0fe405e80bb0fbe) (q (ReplayFast.packedGroup 6 0x184012801712c60e141e8844108a6338466b81c9064233c4084829701a6325c04a81bd09be34ac1fc846d11250c8602b817912c6042c05d80610642453464b4321802e015c01280bd02f20e1422083d112c6042c0118167002a0d6c0308108845f195c2ee4109807a131c0768cd703920664084875d0eca1dc416c817b1a56137c66741b789be063a02bc10b02f2008c1ad8015017a02ac0db80570832059c117832101da155c25f837512863eea1bac1c900ca018466e8ced1a2e0a5c069846d07f21d52190c06119b2371405e80ab1f76106211ac5570a7908c60e480d30ea908be11780bd01561a42117c07b00fe01e405e80ab00c2323464a93fb193647746e29233083d015e00a810b00c206dc67881790046059c8f5835b045e0a5c0698061069234249f180611a2601041ab81c9045e03b402b823121da1d346748235020d08c63b382310ea50bf612a87a926a108d6030819327c108c61c8812e836f37b4030810b02f206dc689801500c2042c1ad802302f206dc6e586831a5e0fec11785b10df60af407683571bd608d42f2823108da0b6483f839c8463042c0bc849900c234ac2a88231212e232a118c10b04620de44d44235802a042c0118179036e08bc6e586fb057a16c446889b50463450c435879f04a108be032806119c106de05e80ab045e34da085c1b7021600541d881790046059c032823112c63952118c1b7021600541d881790046059c05d823112c645b47434231821605e44b181b7002a0ec41ad81790046059c0768e871cc61bec8dd824b0e7a1d9419088da845f158c20c41b7821600541d8835b02f2015c117838f1336033c07680bb004a005c2a08557097e06dc1c281c901da08d43b4878b03f606646d0916d1b0106de2a081c9019e02ac00b81b7046208d616c923919c63f3a117c1c9019e042c00a83b106b605e407680651336155c25f822f046a0b640db8ece846b150406780ab002e08c63b4878b21ca07ea117c1790aae15040e4835b01da00540328cc91ade3b3c0cc90f705b1042e00a83b106b600e40bc802302ce03b405e80b900ca0bf411a8459019e08bc1188ee71d961bec1ba806d1bd63aac28b810b096a1d743b282d90a7a3b921bac3b100ca3b2c01c80ed19bd08c602b838f04620dd47a4438f8392033c07691bb04960a5c39e87410eca43ec43083930722495a118c1c9019e0ec407680570df6376c6f58f2b2376092c14b873d0e82224488a876507222182117c3b1007203b4032822f1b3a35cc6d9810b0df61d8c3a18deb23763612117c3b100ca08bc7738ddb1d9508be0cc8079019e00e407680570ade01b48e781c9019e00e4076887110c208c4117838f072243e22b7c199007203b48b1445987623a146ed8e98846b0d6c00a802302f20bf41d88167004a005c11a84591d0908d60bc879704690be63fb8444846b05e4011801507623f1c37d80651d96072406784ed06b600e407680bd00ae009417c85070a1a0f442628fbf08ca01fc1f9835910c21d543b3876f0e561f7c11a839c85f305e4011801507623f1c37d8c8900ca3b2c0e480cf09320d6c0558057002e02546ce8079033222b445c86f110da207c2a383f908da329c17c8f2b1bae3f2217ec3b102ce02f405c802500420bf42818cab0a1615440c783d11d0a3f147268fbf08da132c16742fd898612fc1d882fd0ade33246f58fc68adf3d248968f2a85fb12fc1d882fd0a2f01941258ee7225a3b2a17ec4bf07620bf46648fc685fb034401c806d0e7e43b439e84b90762059c076806500ae042c44888c71d963a141c88297281d05e61ad80ed002a0404032806300c205e41d9803907620bf428b8f371dc63f0c655816d0ade341c7a2456f81761ada28bc35b0202018c030816d0a2e0bf42af86af02f200541d883b300ca3b347e5927f19463cb228bc2fd08df159c2b7941085fb005401182fd08de144423686af0e9d11be00a817907660ec41ad803901da040405c80ab00ca018c030846f02da266c79b8ee31f86082c28b81911bd644947a24517817202ac0128017280a082a17ec0bd0156106417e432185b248e499042fd86b605e400a83b10766040479b8fc305fa44b40318067092a02f405c874485fb00540bc83b307623f0c79b835b020202f405c82fd08da3fd429b92ef22590bf61ad8179002a00e41d980ed0202018c030895d0de205b443681f1103e15342a782d909ee13ec8f7876682f300541ad810100c2145c1d7846b0642344c0bc87bd12ba12b417e47bd817a02e40338063004a005c24a83850e8b4bbc29d42fd8e9e008a0bcc0150a2e0ebc03083211a2601946708f3706b611ac0118101017632ac0bc82fd0e4615ec3a2832712d2231c33782d320b233c23a2d38722590bf608082fd12d505e600a851706420d6c2358101095624fc08080b90156018c0308021002e05b4102818f199e05e404a8c9686430d6c28b801508d6008c080806500c61d140f8899b0ace157c10286af114e0cdc194896b095624ec22e86bb0f460d3c19d8321067a23f23d1d2c30f951d3e194896a8e8b0404652451786b60404031806102da018428b8d288d6f50946f24517817a02ac1ad80150a2e1062346c3530a9e207c3e7451781da02e405580610042005c2a0855f0d5e34c40eb83f908da0b643b78205102e229c29284c7031e) (ReplayFast.packedGroup 6 0x4a9e3f883eca527005447c528b89fa140427c8a1aa4ff013404a526f8a02288a935c1f7221d497e19e834e86a31e143e881f7066e0ccc19681770676499c1a88089057a0a4292bc0db0129495681886f0a4a34b8c9c6524d86760d32925c1f7224948ee1ff840b0d3d48e621e818d09c948ce1ff83d2a44b18cc1ad4ce58a32508c672521b8dc2176290cc519273d483e1b683d2a41b0d9c20383d2a417063c1995209867a2d2a8f7c343065947ae2c0862723bf41cc2cd51d98b02189c9ec51d1828a12528e7c6db0bc546f637085e2a37730b42518c0aa36b1474266519f8da61474891519381820d128bbc08708b611741b0919ea2d7146460351698d92498a8b1c83d10524c9a8b0c4ad094a304a8aec01512713a6619e8e98a28300544964da18d9a368217cc2f90f9144b60bb81bea24b4584375511b8c4e497a88bc17724b9442e36a833d0e35441636786ec83fb07f406250f98d561baa87bc6e10919439636e848c8ffb1ff44164cb7996e1a9c354860327ae134a65bc87525ae201c65b50a786de0d842d550a5a586222284fc4a909562ed284ec6bd0d72123284bc1e301f2063a831c8650dd9400e0bb832e9f9f179c2c28fce9b6f179c6db4fe9909e19ca7f2c6d10c961c627f1c0e705cd3f861a1831c9f9f1b6c2ec4fcd8c9219345e24bcf8a2a14645e74fcb894612b45c34fc9884e4eda789c427276e1b247894fc180663efe21c86be9f3f109c92e90a708893e063e8834c9e6f14746084f2d989a14546204819900e206278fc7250aed3c4e85286ec9df312a42264ee592ba05ca771c5850db64502441c8830dd518162c1864d0c093b5689b8dab2841231e4638bc89d9f4af43248ecd907e222c38d4eab83ee3a668a586ee9d23192c99f4e6383b6031272ec05b220939560fb838e9c9b18b43864e358b0237b2718cfc10b3538b63128c5a9c4f129c2548bc09c4b1b248a34e15894e12a45e54df7a57a18949454def85a64c026f6c6c9206537ae3fb90e7088a1ac43014de5856a1a7244ec0151139377e93592bc9bb7005448c4db38d8636ca6ebc1f70341372e15a869a9b8b129c254849b174536fe0ed820a9b67189c2c092d69b53318c3168c589b4f0ad43344da1894649d23c4c0cb0f111e960e887a48ec7102c3b145b38da216ca6cec07927d136161bc93be9b03033c0fd4d7388064d326b7c1d7249924fe071820a8cf7189c49f455d8aba19ea6b3c649278535760e993e49a6f189c9e542e98c4a0ba2635c20518d534d61fd93469a63039c99b4d2f855a4cf2692c1e126953486073916a9a3f00f492544d58856135268bc4ef254d3456317926e853f0a7c12a487987e621e243bc2a110ed21ce02f88729a0f13bc8314ca38a0a328a3a2c1e70e8906de0f381b699db189c9934ce9867a430a673c1ed2201339627b8fe899c7141c9494cdf83c2482a66ec63b256d11be2df846e99a31c8c9ce4ccf8236453a163c043058d33360f3923a9993012c8ec4cc78c26427a661c60f051232d46618096998b449c1e9842f06c21182661c01d003e09ac06183d2997f160c3014cbb8b621ca265bc6b109a532d605780b104d600c41e94caf881a11d492a4cab995623ac31d88f09957190c31e89a0994b01ec03f8423085e134c4b74ca3830a21c264cc2110485325e815827c992b439c646c84f0ce9322631a901c936b0aac12447518ea20004006931493530844123499b8c5a16624b5c0d10e5125a639e806e92c70d5c1cc495da3ee05d24acc0db0131252620582b50c2a199a394d2510e51250e20881ed0a751a8610786a0927f0df499348fd8c5e18a43198c5691b7142422e48d181ce038c2b948cb8dca1b8c1d448c78c9619245e148b98dc616142ec48ad86660a0c84644559a5a11547ee48a786fa2ff23a6c0370e99228e4288674912727a41be89e09123084c1154871885e1392418c6bf20ca205e2c880328fa71b2468a47bd86be40fa3cbc5c327e51d8e30a83d28ebb085c84e474f8b4e015411582871f76105a3a6c0c922ba01b23a2c40928551cae39086b786521bfa348c2df0c820b9a332c50b0cc71c946f9456f83d20d122b4c66301861992180c64b0e3622243e1883506021acc2da45178afe4ccc325883088df1ae435e821908b30aac1224453a2d205f21aec6330b310d6e365857f27a61bb202bc6332065008e2d893f4802b02f4055806306b60054011805708a60d741d98e310832114c02b801506b6008c0318061020205b41ae83b300c638c41d8846f1c490d760318061020201946618cb7075e330465d8cc71a3e464c65f835d1956413c3578cc508ce116497a896a88b3018c0308cc301720084255893f12b205b42658205031e32d21aec7bd1f9a119c1ae445388b2015c00a8063017a02ac01280170832114c8da8e3488b3015c00a84590a2e0ec42b1856900c602f40558715232634d4713451780ae252222cc01500ae32bc229c063284e0ec4711439189e2109c222432190ca13c421382f882f31bec2fb410b867a4c82084c6d70de1015e1ad8015004605e4085805702120c821c7d30b0a9d0c864b1832086eb155c26385368643059c0308cd70f2e0c846788ce51a590c860308d2507e601fc0328ce101da0a5c118846508da34ac65794188213015c08581790046059c1ad80ed002a040405e80ab00ca))) (q (ReplayFast.packedGroup 6 0x439c656d01f298d2da66568875203e20e4a638b11187a45146678b68995b08a419a951316222c5c656864d0d7e4084372833d159d37163628baf27f62b8261dcfab218242340c0894b02ee00a431f94f50a2a4db4407888d2822545428a83c318761614a1992f91b8a14d42628ff098773c4c5e3494b8d8a42340bb94f5166230ec4a58c41175652ac589494b9c2a14544a5936ca9570cd4a554c3ba9ea1b14598951f2a3200a41bb92af187650cc6069513295550ce2c286e128661afca1bc437207530ee20b8569187650dc3248ffea86f0cd4a1b551995c22eb419a9518aa3f54541e1951d9ace3c4c5e6551b864a0bc2a8cc649059a214aa8bc807099d536e014803329b602eca1a55158a2a42ea957c4a7255e424aa89c33515fd42ee1bb84a721760e4242bc81f10ad50de58a83c3286d54461698a5aaa1f013c0e0550d8c92442a61dcb3129ea21144278569082e5434a878c3b16221924a54550f8c9a3ffaa86cb3129b9542e1938702aa130ccc495832eaa0f1b445ce549583be5252a82c2c52819540e2b48f1aa30321148c0550188120f4aa7fc37721254d6610994cea5734d643268583257153d627e94f4a81f0ddca0752a3a5460e42a7ec377072153ee31b862915f144c60de91310381370609e8dc0a9f3109c81354f7803a00c41c254f589f213cc5ee54f38b0a4b32a60c62929814db6213936ca9e318a431b8b1ca9ab162c2c494d4a9df0ddc5d554ed866a503aa75c2c904f10c0636a8300a9d32de42538b46995b06040bf81850106162c2c49079195a5352824c1452091539e27b84f118615396162834ca9c730c42138bf0a9c32d342558b3ca9af102429e5353884a4d8a7e5d4d71b8a3f2c9a94ef989ee3be27cfc4f11f3d535ea7194e129ad536ea6d94d4a9c72f445f884a51715538624f84ab1731537e1d285dc8053020c0149486a9af2ee424e8c14a6a72f6c2508b949f574304a6b94df07020dfc286812905e248ac1108fab29aa07c400a8167125a248c49c892109f24b441e193531239537e286842f19460614274840929952676277899ca9af143409482f108c611849158431086608a4a6b4feb87863faa656c53b195953761e194b4a9b702ec13554d983be06f2a6bd03b02ce02ac04b81c28663020c0428330a9ab00cca69c181290d3eae91581c3037a4d6c0c080ab006539fe7d585451cfd48ae041922aa9a3080c0e180d502d9533e154826a998f0cb466386bea99b21d44039026a9970d841e954c98786359a598c6291661443602d910ca98f160c32692b9267d5296a52862b0c4a2cd2a62c6290c6e2ccaa61c5e70e05530631b8b12a817502c38d4df7878613cc6fb885b10ea094c41f901f065a0ceca5754bf8a3a50baa5ed31b228552ee2ef85db2973103c1d254b783da0cbaa1bc5151ace50dc59654b589de21d4403885b107e145468b93b702ee1ac43568603224651fe129947e8fa7146425187d2a967147438c54b189e62d928dac42b236909f63d887cb069a0d4c19d81f1065a070c129808904f952be32485fd295b1aac38d46778e2e19daa55c4ad271d339624d8ce4a9530b3433b54a7867640f21b7c36f0b55529663186311665528e27b84ef17c52cc631786371661439621690e49f8b3f14318862d16493f1662b86351661024e02580929a573f147ed83b11a55528628a9122a93f13ec2778a3295670b145594dd789f6375aa4ec4a3095a2e7aa4dca430c6a27b2a4cc2c522ad45ae28a916aa92f0cf489b5495a0b605ca872c4b321c9524e155869aa92313cc27c8c30a91f0cf45b7548d8dc6164435f548b987213bc62454898a3a145460a54818d7a1aeca4053e1a7c203d4199548786660cbc159826aa90b2dc42778b66a90713cc6145481847e178aa3fc33b066151f628e8c0ea8f71294607547986e61182a3bc373265951d681886eaa8e7014c1c3534da69a312a933c08b24cd51c631f85850bca16aaa37c6e10d7d51b6313862b13d151ae1a0832ca8d3140427c8a3ea8cf4c2c6255465869e50248615463867a1bbc74c88630a86407c861545f89f2517aa30c50113a1517e2808a38906b20f441a85b4a8bb1414217805500a21182a2dc5151016222468b9459a16e514e0bb929ca8a30cf481e544f858a40f2a24c4f317c1510e5f48c8915e55106326930b21d24cfa99bc63f266d50f636f86be8daf1b5c37654378c5250c2348c6910d3950d61a2832ca65b189c9969326a8634c2c8749410a85718d4422542786f650964169326a7330dec69b882da73220b2a11c2430bc5508627884f7185950661be9362a8270ddc1198ecaa82319343688718a81f109c9b1540586fa4b8a9fdc4a927eb1b249f4c33524e94f9619a887aa7b71b949ed53e389522dc29f0c33323de063a9ecc17706654f4e414901ca797094c88d527d83e249f29e1c57f0d9640ca8b2d1650d454efea05910aa2cf459c35153bd8dc60c7a8dcc4bb23714dee36e872126f53b5628c8ed4a75b138435f53638d8a4d8a9d0c5e90dfd4e7e958871aa73b0cec196538d87da4ef42cc53518d961bb29a6c62926794d2e323869ea68f013404d5341884a111a8e3c36d238d4cf642d883f26154cde39085eb0d314c5624f84a9181d4c2e2c1864d0bf94c2607382dea5e720a433d52e18c6618dc59252d7a05609fa95bc08b10f6) (q (ReplayFast.packedGroup 6 0x2a7654e82cb1fe23c4a54ed1eb211a05dc5b58fab0a2a333c85a8a9d02162b3254ec6c9228a2a745b091bb866a54128a2c63526612dae8f5908d030a1b0c66790b526aa2c4c5b591bb0c6a0cd4a319144a947189c8184fab89463eaa9aad0b526aa52863139330a6ab1b343678b58a55333b41e18825100e13428f5d3550a2a43048f58b33158a0cd4162940d199e2e0a8f5c4ef2182450484681770d8616042cd91eb104a201c95453858d860cd488b872d101e20a42678ced084651e29aac129211a0614860920918822c5c8a0850d155a0b1413e882927094aa68ac90b5066a2c2a904c335162d3fc625490ed020e48245898635066a3fc2904c627095240de36490309e2743b4a9082cb0d921b047898be315f2528c28a833522460cf46678b529e27548471a82ca8ca31b2436094a10d824824a9242cb859643040148c4917f21b1462c8b290c5613dc19a884510ea221c41c94c718aa1944a6e8c388ca30614197833b226e306c21a86e126a914c60c280310a0e338c21a853107a613a2165d0c11e2631342c08b212282549c3618335296a539c61894e3108a21d44438839298e0b2c6678b7885970cd442288870f82266436a833d19d2442c81b92a9207a467c290865105d60bb416282cb27f21d5417f54b5a1823c4c59083352282061419783330676094c55b82c5296a0d32a95c7af0f914efe21b858f28dd09be324826e9e2743048a08ccf1e254bce21b92d2a28318d43138b329e27549c86090ed22822c5c56d833d1e264db28a0d0c12a4e43b427b86c325e62e0c5b79117101e4502979c4f70d864bcc19e93bea5e713dc361833525e554a6361833523d54db627b851526da44fc8615527a1822fc457e83352a421b0c8768be709de1454422888719d2333c5ab46d7859a1b5a137c6350d8609bc8f553bf866a40f41628ac484df09bc9df884ea2c7458ca6b42fd841e0a5417e552595e20cd481e82c51515548e36192f2aa4318d43138af8a0631bac8189384a77f209c9c25319a63233b23fec7fd0cf54e6e9cd884c90270cf432493be8a4b029c40985249147189c16988a327094c4e369842b0a3a4c4c38e551f878646d2a69c02d29a554760bb81bc9b5f36bc38e5519a9ae43a438f53a18e421b7c19293a0a2e70cd48b993b29f8b01448cd4e3185a619d2137c5810cea09bc71894d6964f3f14312862b0c4e2c9a418c181010604a44188460a34f14548d34ecd9d9a535e2c085fe8e6719343995355a6aa521a993c507030a4a5427494b729ad41ce8399326aa2b09fc417c7b7105d544e1668c96a9df13dc2778bdea13f427c33c54ed859a403484f834ca9ab214433c537590b616049ba45b5846616d2a60c129038552d63e487af04f152ae19a8b0ea8cf0cd481e5433a4ba509e9eb85fca82300c421f53fb82ee45629fac3c307c94bce979872c8ff70f0c1be83911f3e1fec0bb883f27960cca9f4d065070d4f962539426a6a70df49a9534d8c524b8217cc42505f14c664038824a573489c1d652af8d8647aa932c7fd0b39498e058853ca22f18ac9f24029805243b60c2908ca13f1cdc3e64ff18d8a13dc9c74fab8d9a499270ac0c1083137de1628dc58e1a40f43db8d6786764aac13c4b69858a401257fc0c10839267619e902293034c6433c4853859a0cd442949798cea213c7f8884c929713dca8a47e3859219d23ebc4370d7d0f0632494bc877b0f0ca2d43218772445a083c51509ee1b24254926310162224a2c936c805343040148fab29ea041ca78832117e22bcc5f68bdd0d820cd41e18df710ea2fbc4038839257242345f5817703021794a1984d517a10c8608394f11f5653d486083bd064231345da8b1d213e0ddca7643bd8d8a2e9458687d718610c8608394f11f5653d486083bd07821b141bb87e309560c8437847e387862c8419a8df7269a179462743c19f564304a7a8107077a53c4014908d02ee06041e047d78d9212ac9f443c187860ddca7c8f9f101a12ac7e5883f2866519a1dec6c529e22b8c19a8875211a201c0bb94f8820f3eaca7a90c11296041ca7d8b69077a2be45c88aff18010ef64bc83c30a2a359ca1883bd095a1bc4433945a877b2ff42f28c02820f3eaca7a90c10d8a041c70a83bd188253049fa8b12877b385428a93fb10ca1bc485d8bca820f3eaca7a90c1133a53041148dc5094e06441bb92af13021bc4432886b10c61fac3fb90e70fc6407c1f283ef088a1134a6383b707820ef4214803d073a041c87687d693031b140148b171302303419a94d510ea4d8c41c842325721afc3708c3c933b252c7d594f52182145485d899ca7f720248a0d36d1e2705dc8464c3b866a4d824cec515078618a4a8e8f13286217945e3494b9f5653d48608029211a05dc0c0894b29f62da44ce851515f22e4460083350d8212b482b4b6997ce2e2457886c1095a45146678b4a933b26744bc4aff8d8252aa4cec515078650c44ce8fcb095a50cc5fe497995ba2e541e183350d8252d24a5cfab218242340c0817729ea08a401486c5129618fc96a8aff1c2a2da462094c1175653bc5898979255e4514a6a8c0b279e2daa5b4c42716d21fd4403936c96d308a4014844506e616ac8a094d495ff43047d594f5187653046e284a7211a06044a5863f25aa1b140148377255e2da4a1994f3181a2bfc8a28b589fe3) (ReplayFast.packedGroup 6 0x383697d863f26a60894014858719ba196432d861f0b4e457c3889139229a013c177838526be4bec0148cdd0c8e559c0278373058e0d7c1b1906526b644c4a1a80ad018e035c195853b1c1a11549dc86e7092a04ac7fb958122160cf44448e7f0f8629f417f82331765560659b8b3d09522d1a9dcd3b91f963fda706c499098a55bc0ab84651c1955c644388890fee219c37895709c1b0b1c7508e0d2aa2442ca8b88870fee55c2706cf272afe0b14706557faac20cf4734cad11596041c5674e0d9cd23cec7a08e0d1d5a017c1f9807f2859557e351955f0d3555f609c81eea2bf559c8af557baaf640ea8b2c5e50d3a106406184010bba22e4121515f8d4645948af557b82260bc2abcc637050155de1628276aaeb0b141265573863e03ec35f5571955a0e4454a556f9b821312ab6c113006555ae57184a915b955a6360938eaacf013c888556595da2c842538afcaac707ac0b955619642145458b555f880a1062aaec40308313c9e7938d0d04963b1aaadc0151181556615c824484af0a9412b4ca780ba329aaabc4f90a9d551e28c8c0c979f2f3caa34f5d9c323aec78b8d011eba379c73b55559a063c64aa9c24b1d793ec63728fbe9d433d4c7d883491d415546536851514dd553e286900f0066045422e554d8a22549238fc71f267e30f428a8c4aa19f1b9486752dfa5be1312a74d4e916ad552e3688b80aa933d6c78a83491ce9551e5e8851d17b91d4602f8750aa8b1b9c35f554396de2d5c5a390bb16f1550607b86bea7af1b249eb553f8bce1b6c2ef553d8a1a378c22e420383c214f20fec20303f954ee5438a95093a2a82a9cd0bb152954de28384e2aa6b08cc84a55278a2a2f9ca938baeaa672adc1198c4aaa63023c0df552f85a62302a96c43d09c9549e1bb84a71f855496852942eaa430ccc196817f2201545e19e9020aa0b0d1c8115477a8ee118aa77c6491339539ea7384ab093e2b7aa73caef094a2b72a71d4e30956127c5cf54e3972212945eb54dd884e13c4a2c54db8dc2176aa69d2bf02d952d62c093c6a9174afc0de5485802a2382a1ac18509d123b6014842f030a521c01888eca6334c6481352e18da23082476c50b194623b427452a3815e02b41a250ed86be0ea27f4c413082a4c8a7c0c5810bf91fee279931284fb09f46678129211a06140bf94d3005242c428587fb11b6118c7f4843100aa3e027f4c129211a00a485892bf0a16118c102816d21a615ca7c0c53f29b6030c10994348ff712fc014427d84fa3fa43fd92e11f021b241be90ed25462c4a7c0c6c3066a13f49c747fb8d86548457c83351f0206143fd938e9f032be419a86c9065e0cec3758a9110de0b147c04fe984fa1b24a5147fb89e62f8a328c33d069909f6014827d269a3fa4a4194850ff62ccc620842729063eac32847fba90a09f47f4802929063eac0149483269a1fec9049522a90b09f47f48029269a2bf460094831f561b0c19a8b9506f241caa41c52719c53fa6014850b0e4612dc97a86450dba1bf48ee82050af514c64138fe885971924451427da69a430416590ed1f5614c413e87fb0ca22cca298d2090a610b2e3618bdb15fa0cd48768fab05962f9aa2cd51710e920be4178280a83300a49a9c72526a54f5e36986d516c54d4e2858714a4eb02c429f4fab89e613f45f3465198020cd4a0c4531a6a6303213ec42708562f6a014c02904fa19446d085311b4209f401486511bdb13f45f445318a62520a165c51d0595368613e80290ca2311c58c862b218231243608ccf16e22abc662c335058a5142581d3d7204d194613e80290ca22c0c6628c352182316484681771f5642d460c4cc58a1a10bc0c28ca309d210240948cc4960700a4860827d0ca231645fa90ed020e30d2328cb030ca242d413e802921da53ba328c651216a2c0a328d45904fa00a48768ded0c56333c6d08651296937b657a8107161d194636786c124ea12a419e86509607333c5814da1a9560cd40838af49607516413e802921da2c0c385948509de37b46034b03a1da516413e8029211a05dca458da10c562b4c5818b0f067a4c4a6d0cda1180e40945ae54cd8a324512a5acb4f020e2d9a6d0c6c11b41522ea558fab066a2c0aa2cc27d218200a48468185291630e40bb8b290c560cd48129357999e2dfa812c5150daa33a419e88872246202435490249bdb128ca314cc58a1a3312559c4f329992a7637086bf102f163c40b42cb885621ec8cf880f0676400c267427d953a0b2c36493571bda2c748468185185a04a431a850d066a09f424c846306e613cc83a427d866a04a428686eb10ce2acc13e45318a622b329c2d48d00654d5e54e8ded163a18d45f682cb0d860cd49c2849f182644e49ab942125914e1658e833517da4e3c87694209bdb16043138ded05954d5e0c284350a660cbca43833306164d5a9aac4f1084e495628e9144a3d71b3ca50499780aa0e1c418c03104550b2e54e90c1189a4504165908d106206146188177292247aa401c80308e120c6094850d0b02265c216846106e601542cc8825203e20e4a638c4b0dc220c28f5c2cb0a1a04a48608c4d16424504a449384a2d3109c8a2c86510c6202480f9459099d220e36488829fe349542cd4f13a26e45a44444b6b894612a45774533830a14cc6714531830a14c4a4345338a665422566c42f264d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3624a856f2a420bbc0a781c29bc7046c6f191389e7f060408981c09e4b100c29e4f1d89ee153a761c0a9016a0b7a760c1130306070274ec3d30b124be273fc5dd29b641ba734c1832a593856a6d94de9b43030cad24d9985520abc30d46938b0e18fc38a86930d0e343697c8cdc867f0cfc0d6932a95e302b470a49b3a7da557a19fc33f22711c7e19d9022867f333c19f43c780aa16aa19fc711078e13b42858da10a3614342838d0b023606ec041817702fe060419f451b8c7e17949c8433f9e7e14ec2c385f90c7e26a473f84190156031c07092a320760d544d9869b0b564be4323837306be0cfc7d6955b1e4e34347d183b3150d0cfe750833f2ab61c7c7939570867f1bc4811951710ca55fcaa887f7058a518c7a0851b067d26ce4d485870b4e1a0466e83b920a60db435f86c71366387c0958af12ab65594a748e691b32312ca668ec1156d366619a8515204a3c9413a8d9895e35384376945b1d3a0cf4432886310121efcace82ff058a5654ac249b393522bc4aad940f136639a65d78c3d155a2f9c5b783771d812bc64d4959b0de221bc3e8886d103e1b04990959f0a2a153c761834b259218dc7348b1114b62bc4760c2331d813b0e78e834d066a2bc273fcf3f0a7618fc34f86470cb60d1476180c501d201a40b48f9f1f5a556cab2871f1cfe0cd444787d11e993eb64ce94e09f3f3e7caad8fa89f3f1bc4a92902310d655fc3cf833d2aa20b141284ec3a2ba0054811833d11f1342605f90f491ff4fb490943c7878e0ab4ac882de878f141c276850b1b421434196808504260aa416f80ab0162569c667832f030200cc825835521b60cb415482df01ce031c03a85870bf20af431f8d0919ba191c34192d50b561afc1b9835f0d8e0f1c24c84552b020cf473f902317710f1e7f683c72ab63eb21e3c6eb2a4a4084432922f0fee0cfc19e9462867f40840ec807f0a2a0f1c3f39517067e23fc3ad4d09865e05dc19682530b0e18fc1dc905325f20d841b685e50d7e1b1c6848e9d2ab6559473f833517e2564c6184e9da9c21bb4a2d886510de20243e8959d066a1942684c32f02ee3424aad8f9f1d3a504c19a8515281a550a684c6eb10c6407c68495991cd255fc6744d09a0464c841fe8f951d8634248b28f9cab4f161c31f801f00aa0f442d5868319b9569605882de9e7f18fc32c923b19b93b7660683c31849349e76e8d2704963cfaad1c025017a0f427cfcbf1186253347cf5413975e30f45568be728262dba578caf106ee2b82ad0c361006556562558a7cab0b2a341198beaa8b7450c25484ad10ce516c5c4556181da04baa66cbf106ee2ee2917c3f5245d518e5a6839116c942ee58b8afd2ac242ea706c36d07a1342e040863f1c1a342c286812908c2118c211842d085e10c4219849926a640ec1128ccf002a4574a4288f90de224744918921066a518ca66540f96420cd4a074d0bab0a0894685558583564caeaca832e9a1718fc70693530052161c110932b1a163f2c24c8229058e0204ac2915d2aca50dc19a811b02da14cca74813b026e0cf4a848033036610dc38a91dd0d7e19fc244861b0656094c73f8ab717e230c416295938d8a40baac2c63f1c1a4d4c01485872656342c7e5849904520b1c04091430d92219443188090f7e025c88880ab015a02c4a1b92a30a665424a7a853b02ee06cc0d787150cfe33740b683b90256538419e83031cfe1ad42698bdd09562e92a70d4e1095a5602a1bd437279d4cae31f93530b5608942c380289a17089431f93531c1a51c401485872b2605dc0c28181036606ac0d7871523ba1a4c33f861b19ba094c9af832b07720fa43a28d0b058e0224667955b1d3a0cd4a0795a10f9253949959585150d568619a87af101209dc68b82c51559503ea7a8bb917e230c431b940eaab753d4a47833d16f21454aa14d0b805233741f483b905e2161c04080890de221943d7955b20760db4a7a86f110de1f44436881f10ce0b1c685959b2b3e516cad08ae12b0a153aad0c33529ca4cacac28a7aab3f53d4378886510125664acecb0d24ba2bcaaccc6c12b31566ea7a86c1067a39a4accc3350c6e4e3a685c6bf0622342aaadd4852ab6565e19a9576ab2b077c6679508a86f3ec4a1b50bba1762bb27a6cf4d1641564e1978229012e564666792a2ab1f5214aad958d866a5392aa5c71d2186552aac5ccff1e2a092c75c558983d605b293ac0ad24e9561e323861aa5c31b4c970556f887e03dc17852dd827a433c96e9345856e0912762c2bb0cd93a7e20683a69d3b2bf456d8b2126da2c5a740c46d2689387e24c84951f95342e179956f1a163a7438b8e9e9a173b147918d0b1d02217c70f4faf879e33727a6d4e5156d3a7674e8faf06923d32ac2ccf10692560e7ca8d0907623e72678ccf11e560ec479a52fb8a0e4beaa9bc43901fd54867ad8f870e2e3e2a97dc43d03064bec9dcd50109d14bee283953709ca0f4c0c190789d3f3a7c7a88349204545962d89244a29b48ec8934e0d9c1a0dfc286863f26a6013c040822500524d6c2c380ab015a02c48b283d10c3e09a4094903b201e4534aa751658a1a061421784e52a124f4429e515faa9e04548a6c18101fe05440de4e0d8c7e4d4c97d8e0d229a0a14014865719b945362f2863f25f64d4c02791f10052023c10f828b070a4b548b292d32a41) (q (ReplayFast.packedGroup 6 0x26ab0dc22505c13ec67d88032a9ab53542ce561986ee13f43199250a96f079ca5b5617886a3832b0ac3b70fc20e42b08c0592c21584e06880d319ad584602d805f1979399e0678e66ac1f01640688295014d50be28a942ea1331b34289909890071b4c401871cac1b109436991370a32126c401560b833200f406586370119582625f846281ab140c285818e8087010c06a5607809a4442b02d3870a1212c4b01c05308b558062159382abff19242ff53ada75a0cca686c58d1a1952be2868460a60b195c924511f810a0ad4aa8431384220c4c9824cbb87f632ea2fec6252bfe20fc2fe94af0d4e447aaffc88b10b61a9438d55fd88020eaaafdd10b28124eca7f9c57101ca15d27eac6c509fe211276fcedf1faa16c47f955f9849635d2afbc2bb0cd157d6125958eabe700dc04652a989e64aa2078c0f1025d05ee078817aabe3131c0c755ef8b7e1afaaf6c35907e60e5aaf5c03700dd57a6318862d15c9532e1ff94caabcf1424af355e580365792af3c4bf0af557960178386abc73acc17d8f58988b1c8c2bd4217842e0ac41214bf3988a2fcc2548c54abc3101c1b383acabbf0144178400d801a004c8034e958c963a44169888b1d2a223aaeec2af22f24152ad9c63b2b651eee15c824880e303443dd8070a5e3144c97855db86760c6a25bc723096d3c4e2518f12abb3576401955c1a812442a459c32511650f2e19183cb2b81576608782f0abaf04a417855d58a0e1fb2ae9c40907a1497e19b925eaba304a4977485186f219cc428835cab9f16342ed55cda476196430c55cb867608b418d55c9906e222aae3c3cf09c54cce9998e9092c308944b055c58b0220ac2cd538f8d82140419b938eab87015481255c186464b729bac6c326e9567624f959d0de156fe2d88f7892d70a5c4b555bd8c663162addc26704ba00a2adcd0870e0a1c8420f53f787f24fda8cac0e100c207b48ca55b787e60d641ca55b58a8a07346c0475f81f206da01cc0390ebd47360eb91cc9b4f18546d355b38b0e186a438c50510e11f863fb87e0ab6318241e955af81a201c2ad6c58d24f556ae1dc8618ab530ec47e355a780ca018c35c831eab4b336c2d88cf8ab471b2c2bf8056ab430cec939559f8c4e209c80e559d90ca1fdca0b559b865a094ca6b553f8b0a019c032953ea667221c4139332ab2b0b2431894bca4f718f493d5593a2862194ac8c82728ad248e00a89229baf0cdc6eb45178da2145a25bc6dd096d48be288922e9a1b18e46864f818c4e3e02a1ac5072869535e31394d698d71c8c6354d1f8196347a68ac4f91a2939a62838e6891a71414469501b8dbe406a1ddc07f077550b602e942c8e63016c398556183925582ac7c7950e8601b40028238a8571b0ca1555878a8e36ac38e55818d862112abfc4f30e5912de25b86fcaaf7209c2ce498193021bb2ab8c2d3207953fe27e94feaab7014c1c2555181ca44d2aa3c4bf11b5452e8a586ecaa8707dc27d8548a2cf459c34c55398c5218bc631552d8a2a430a699c55d1a65549e0a084931d3e1242a90c141063d486e1d1865d243553a635d80fea9c300cc086818108723e7a06ac0d5012d537e2c4837f0b554b8636492e0a99b109c22554638a2215d2a2dc3ff0831504ea7094e8867f089419f515f8a1a403c8af8032a81f5224aa38c30a7ff077c0dd539180660604197522b886e0dc27cfc13701fd1f5e37287d69bc7146482b4d0b865e077ca8443cb8422433a19fc33f0796126468594710bca01546f182210252117491586bb27fe403a6f1cd0b0796378c7e586e10c7e0884a3880550b0a17941c292d50742486c2ef865f25a6090a685c3cb09320cfc31f8d0b02524b449a98f9f22ba005449184a312393eb66ed80150952248a685c3cb067e342c31f8fad26a6559408d8ccf038653a40f8833d27661f1c80f954b22161444323932b1c3e0fa466e8028a657053c1784fad8c7e4d4c1e5833f1a1600a48a18863203e3f2c2c38fad086a4f3ca708ce90a224a527d6d14310de1f4443288090236333c0e081c329c23eb40bb81f10c8e4ecc66e83b928b65672964c65b1b321a7a909d05b02d942ee08e93b087970f2c6f1c63f26a50f2e1e5833f1a1604a40e18de31f3f0cfc094922b1f3e3b0468581c307020884abd81672a9d3efe1d3853b092d3e7e7608461086640ea760c37f086211826f1c1f1290a457400a83351d32333c47c4d0d8cae186a349c6e11f7d0f2e0148d0d22ba0f2a33fc2532b0d0f2e86d8d0b067e42ec6f182291e7e18fc38a858720761a4c2d591dd0cfe3b0466e83cb281e3e7ca938ff4a1b7020c04283328d271a4c825838506c20d8c66e94350cfe503c7a782c5150e2ab428a9538a17708a486d8afd164213dc47b863f0e2a161c2d5867f1d8242ea86dcafd164213dc1c290bb079e0d8ca1a504b89fa13e45f84f4d8236070a686c0290c7e161c7a685e50cae3432812c0872b413d3619f8d0b1e9a18fc2c385ab045240948f88cdd010a0ad4323865920420cec1c2832f004a05fc062873582361cd2812c58725f13b067608faf20753d362c3863f067e1c5433f861b010a1bc443787d11a1609a41148f3f1bc63d347d7818500660cbc19d958e9e9b3374ad18f3f04ce33741f480850b0e40ec1e5836d0d7e3e7c7a68ccf0dcd3d362c394371e993e7e29d8745296d) (ReplayFast.packedGroup 6 0x3502b60c1c5068944d61579134a873033c037533b871a191c07385dd0d2a416499d828d0186414420f4de9a872007c822836706be37a46a456afad2634faa1cc40d074a11fcb5050fda1d61a82690c7971aa907160e28d4e91030fe44408d4a838b07140eed1c319150716b578d3f00ba07146aa81dd1a8e077c0f481e503da34f469c8d3b25ee354c067807b1a42352c44090fd20fa2184232923f0f7a350c6a482970496456e01d90dea1fb35540ee8d4703da354c0f281df1a7a033c6908d4b110234ec03d96af1a7e01740e290fd014d22061fe83f51aae22046a650fdad5e34fc05f829d052e5b02690c1dd1a8e079469d807b03be34f406781ed1aa607a469c8d552d5e34fc0e280bf07f211b46538e811a860a74b5f8d4083bb355405f81dd22da350a440c3670f2d07764408d3903ba003a440d6af1a7e0bec6aa81c5018202b405f888122b643f40998d3b1a7a079c6f38d531a8611a469086951aa20a347dd841e91035abc69f82fb1aaa071406080bf0eda41f487594390496350c690869520b20a0c69e8d41019e01f410786a1110216b482a8d56a8735abc69f82fb1aaa071405f943921c20344b60cd411a865afe1418d208b9b1b8423985cd0d7d5af638986a2ad77034c0688d3d02ca322a87ec1dd03b643f469c56b98b960912b5bc7171aad5ad63b787df07355ace1fd8d56a0ff41fc099496392c63522b58c46d07355abe05f914f19315ab61798242a00f401cb19c821000a58cab55c1e9028559e614c82a71a86355c07384052305478eb3c8d56847b353c1558d430572355c06180bf0e2e354c29e855f001f0d2469e400b83aa016c17d8009222a44a43c9800f04790026004800b23c55aa603e820f27f2092c8848c8aad4f0a4c15582ad1a7e351c10782fb2d4b08f487993dead47355c06180af07f60ff41fb8d4f1a96354c6a683a1241a163468693110a4e107a12bc3f704ad5a8643f8d54ad3f163435f569d8b8a3552b26c1ed0c2a593429f569b8eee3512b4cc00f04715a5e1d98d4f0aae35428c3c1cb053220820a6c14d230e5a640a78d44a30f055c6a2414d82aa0532188c297053a350c8c38d40846b101411a414d827a05346a783111a8e0c5cb4b8d4b07f6465415d8d56ad3305d41848d471a9e0c4669e831101ce43be1a48d42862304f409c806305e63544b3b8c8b02ea0c341888d3f21de352cb4bd227207d43be04f80a507e20ecc1f983fb1a9a355c04380c5056a0abc6a08d43041e092c11b90ef00e55a561b3903ea5b7419496d56938b9635528cac3f9232a354ab48c2b508161854336568f861a3512b46c2a928055a2e1838d44a1fb43f469d4f9780fa3e5a442c1c5039a07246a98d390806155c23c853c800308ec44290fb000258ca0b2c1651a895a261258c8b2d0f470c6a740138b620fec8898793072e004c011568582d23512b41d0db20d546561f98d4d1a9e021c8ca568189be4222b3ec07d00f635041958d3aacdf170c6aa517da2fa34e29f3cd4502a6055c64583b31aa1490eb378ec49a6b0fec3088d568fbb59f40e381cd039634ec6a98d47257e120424487dd27ce34fa3eed2bf090e0cac6a08d4b02a6322c0ab8d51076611943ee8ce71aad1f763ee8d35000e490a3eec3fb0b6201f4152806300ba0e5c3ee91130fbe43ac3a3887705e659fc88a814f248a01bc69e8d49006a071c0e68d3b1aa6020c07c92bf091212048389065006559fe067967d829e34f2b3dc4872cf31c5c6a9567782a63512b3ac5b106ae0fec1ce45c18516559a2ddc5c10b753f0e27c8637066a4eea694cfc3076234a2b39c47f090a0862b38c48b0d7d37a66f483db1a9d57e607687308d1b0cdc27d868c9cab0cdc72a55cf8db6195cae7401180220e524dac9b5042e34329f7c33303ca0cb26c3c2010ae5326e6c395f9193533669f78cd8acdf184c1994dd18b1a473a658cdd11962092c6e1566d8c6e09fab35c6391b32196c34d5669a96e14f2b33c19d2769599656e84ff13bd541e3699506a1b31b7c86c5663866a0cdc4ef566183ce0cbaa37d2f907052ace3148ab29b5710b4a374d079b56341a4d1c6330c52268ab2fc087010a47b21c7c4f9071d4bf6040808325f95976212849f088d596e31f96598e4a26da4b8c4f309f225c2b2bc081010a46aaa13c3c30c52509c26656558a061c528ecc6c323b14c76318931caca7022c1f756519f761a8ab27c42b099d22ce36f88b29d8708947614e5589f63952b26c53d0a0613a29cac0b7016a021c0429394ac9706540fd518d90e646346ae56498c925652b11c5852c45591e32087ecac8b18a42808844a8eb51d467656438b0e00bc131927b23e20ccc205818d07a1590627c84f3185958fe042808723e158f606c8094a93f527c51e84f5185958ee17880511ebd11be9af846f0c3558e619c84fb108958de3168674a65f18b4997563587fe106ab19c73d00d958c62bf9170ac5f0cf4b1750738c4e41cab17c6cf2295389e5fc8e27189158ae255962aac5b2ec47138b8cac5712b45f45629858e05b21d1c3a30929536e2fb94daa23b0e2c88e9456ac4f18f42c6861a9ebf098c134822a8b6b1b642da4965864a259270dcebd1c360bec7af562581ea06dab11c2170bc5588623a906ea7cf0adc9f352e3aa8200ca94cd2e32531587e12f8332a3ab00748ea561d8096))) (q (ReplayFast.packedGroup 6 0x5a94232846b10ee354c6a887910ee6353c1ba817c846f008c6a5809f1a7e16c40078d3901d6008401381c5046e031c0628d4f08060ffc6a9918d1a9908de0078d39013e34fc09782fb1a8e08dcb60412f804604bc6a542378046352c1fd809f1a7e16c40078d39039e01ec18880eb05e61cc40e8c0231a96003c69c80eb0042009c0e280c7018a353c20183ff1aa635bc6a6409f805a027c0e896bb08b2350a0e8c177013e08dc01681d101f508de0118d4b001e008401381c507e20fec1fc8d571aa60ae406280ff087a04c621c9274813f355404f96bb1a9e350c155916c813f16b46aa85bf0b8a027c0118d4b1aae04be1fd80fb801e34e403d81cf014f03ac1888730813f008c6a58d5707f6003c69c81cf00f6016c18880eb005e00b40e282f301f6350cb5d8243042e1d4c3ad80c30ee61f7c0be84c726220f646a683591aba0e748c58d528047003c69c802f0046075c0e78d531a7610340534023801e34e409880231a7e0bec6a3812f1916027c11b85ad05e60c440e2834505ab0ab41598d431a825aec1258f96804704c4179802d2292085c1218d431a820adcb5d80231a8d04be007802f003637a482d80b1074a420421c96850921027e097809f1a8d04be11b813105e6003c69c802f005a0bec69f85d5042e0b54121409f813e322c1f88237005e008401381c5025e031498382bb05ab5a8c81f8d4e825f03846a7409f813e08dc098800f1a7235542e58d3f05f6092c6a38d43247e353a04fc09f01460fc411b85ad001e34e418880eb005e0e94232812f20fa563cb57429f801e34e40108027038a0a7a11bc02f046e0e9a14fd20301ce351c8c182fb1a7d04c609882378802353a098c01b1a9e04c48228c8a826308dc6a196bb005e0e9c2d683a5062204c483e95f52d5d08de6a7802f074e0e940108027038a08dc0738869226a440cb514131801e34e40758465026108de0078d3901d600bc11b82ab055a0aa469f8d471a820e941d384650b5a0b5412bd0f30d4108de0078d39062203ac0178021004e071406280c701c634f40e4873100f634ec053c0fd2d41008e03e800f1a720c44075802d038a07540118d43014e34fc15580fb0e625b146ab85d5048903ee155802d2d59029e12b800f1a720bec10780231a86075403e805b062203ac01780a70f4e445412d85f90c9e355c157966f0cd9008e0078d3903aa01f402d831101d600bc0118d3b01f6353411b8d3f05f6095c053911506920fd469e8d4f1aa6337c0c19042846f08dc12bc40d081e478a11bc0231a7603f42e8802f074d03ee0118d3b01fa00bc20380fb1a7e17441d340fb880e008c69d800f1a72075403e805b062203ac017820f05f6029c3d3911504b609542fc82c52d0243846a987950a4641f416a40a78ed21e4c09a91c50d41008e0078d3903aa016c075802f004605f4263823701f634fc10782571a9a42242fc87a51a42029a12bc0eb001e34e40ea802302fa0c4403e84c7046e03ec69f82fb041e016c0178257075a119489493df078a44ea12bc5ad04ae59bc6ab4237881a101c6a984cb1a9903ee03e817701f65a4c0078d3903aa0c44075802f005a0eb4232912903a30bcc12340fb801e00bc1f880a70baa54dc1d640a79aae0fdc8298d4c8047003c69c81d500fa016c188802f0ed6029c1f880131a7e5a4c1d340138ef21ea43ba8793041e0bec14f82c5046d003e2eb80131aae0abc6a182bb1a8e35140a7800e802707442eb80f91a7601ec07d83110026350c15580231a5e59dc6458d55211616f46a5508b9a7e01741fd8753019e353c99d8d3c9a5f008c2eb80131a860aac69f805d01f234ec0e8807b0622422c3a996771a8a59fc645402381f234ec2eb80131a860aa46a082ab1a7e083c0e880c3062203ac01791190ee6096c0be85f90bf6131c1ec8d4c8027004c69f802d01f635546a2830d048e1724af74013ad125aec2eb80131aa60ff40118c8b015e4422011c1d100ba03e469d807b06221d648758d2f1a9658cc0114d2f8bae030c01781370749004e017801307f6353cb4e8d4a80275aec0e8805d01f234ec03d8311222a175c061802f1a5e352c9f380129a5f121c1d241d18bae030c05780f91a7603ec188802f0042009c04e81d3038e07446a98d3d1a8e41ac0b28d2f056e355c6458d431a7e092cb638d4b19765a5caae8d4ead8f121c1d685bd1aa95a76243903ead17185419945d7804e00840e285d7018a5a2c6a38d450fbb0c2495145d78fba175c69f80f91a7603ecb478d4f1aae100420183ff1a96354c2758d4d0b62132cb438c8b01a2033c6a18d3d02a23544233933b026e302291fd23f1aa91f76b458d472d3a351418487dcad3b5a741ff8d4ead3b03e469d807b06220fc42eb8d3f00ba029c3b5969d1aae445488980eb1a9a35746a9840d1a9616c41ac93e7072d5a760758411081659346a9568f8042009c0e280c7018a57862028d4ea11703e41fe83fb07ee354c6a58d4d21165782b45c0f92539175eb4796c68ba317442eb86be86235a2c6ab83112d3a0c44149802d04895a2e1888293005a090c1538d472d160c42b63c02d048559366ae8d4ca91b593421e853e862334fc0108d4f054a355c0e2840506215206a40948cad4b0a9423685b12d495b161fd83f71a9e352c6a6808710d15afe15496beab5f092cad756c38656) (q (ReplayFast.packedGroup 6 0x35246a585c30a7103ee87d942921c216b40a78d3905f6351c15d86670bf245d2053c165191603943408405038a021415a911f233a019c00a8d391a96059c6a8846b00e6463cadb8d4d129218542d694cb12c5027e2e2934e813b0d7c3cb40279aaa1a0420280e70835008e0b38d44802707349a1400f9a7a322c00780131a861a2405d80ab07e20b8c146904f0839003e86d81c5001e0abc8cb401380ca008c69f400f9a7a350c0978d3d1916008c69f83f1038a003c013853d00261d146a683f31a961754b3982448027071497b80131a75009e0958c9c8047217c6f3802185e60b52009c0a307e214f44a18465098e114c430400f85720aec69f8de71a8d002601780231a96004c69d800907e20fe41f980fd1aa500260098d3b001e34e418880eb0042009c0e280091aa6029c04e809f1aae03ec20880c51a9e0c148d08d3d0462350a07ec1311a99027e0048d53013a004c69d8021013e350c8d08d4e813f008c6a580fd1a7e16c40048d53013a027c053800f1a720c4401080272d1200340e4823d1a79027605380fd1a7e008c6a5800f1a720c44107809d046e355c2d8800b1a8e0ab41598d431a825a24a148d4f0f321f7c9a496751a9a41046a4409d8186029c07e8d3f0012354c0118d4b001e34e4075809d2d76353c6a1829f055e0aa409a8d571a821db42d890fc846f029c07e8d3f001e34e418880eb05760ad46a38d4103aa0bec8c8420f814e03f469f80091aa6004c69d800f1a720c4407584df1a9a01fc10782371aae0aec6a381d522f508de10780131a7600246a984df1a9a131c05380fd1a7e008c6a5800f1a720c442d8800b230a351c2fd82b31a81083e06180a70012354c0078d3901d60274b5d8d4f1a860a7c15782a9026a355c6a087670fca08da053c0fd1a7e00246a980231a96003c69c81c508ca11ac6a880a72d76027c6a78d430186155c14f82af055214dc6ab8d410b621a84a268236814f008c6a5800f1a7211ac6a884650012354c0108027014e072469e820f047b493c6a7420f81863492053c0fd1a7e008c6a5823d1a8e029c15682b30576350c6a08d5700fa083c2d8968927f1029e05382f3047a5b046a340a788ca029a11ec00f1a72119407e8d3f05f6029e053800f1a720c4407587310012354c0098d3b0042009c0e2807f1a9a102426f92750189029e0048d53002634ec0e280c3014e01fc6a684df0a7d029e00780a71a7103f607e80091aa60ac46a082b91aae01f418882ab1a865aec0078d3900b60adc6a381d50eb61f9c11b80c301d607148c58754846f004c69d80231a96131c26f88791a9903f60098d3b01fa00b41218245259a16fc6aa41d1881204c626f83d0813f008401381c5018e03142018d4e801300b40048d3f013e0adcb5680091a7e027c15b800f1a72075c0118d4b08da004c69d831101d604c4894807d2d8504c601681d0813f002469f802d1a8e027c09896bb1a860aac0e8c1d10b5a0912098cd470046352c075800f1a72027c0eb846d062244a407d96b6813f002469f82f3001e008c28880131a7603f401682470486376411e4009801e34e400482fb04ae351a004c09f1a86008c6a581311aae16c411b800f1a72075c236831101d60744004912884af027c6a180231a9604c46ab85b1046e071490242378046352c0078d3901d60aa41568d411a8e0bec12b91cc8263027c6a1800f1a72075c0118d4b08da0c4407582af2d1e1d5407dc0131a7600bc07d409f801e34e40eb80231a9611b418880eb2d76027c64581651a7a1d5403e81311a8105f62d89689001904c60098d3b065604be1a48d46813f5aec0078d3903ae008c6a5846d002634ec188802f049600342d88d57013e03ee03e807f1a8235342058615031a0f6204fc00f1a720c440eb80231a9611b40758754801b4964006839c8027008c6a5800f1a720c4403d83ad1a865aec0098d5307f23a02009c3ad046e03ec0978d57013e003c0bb94e90046352c00983f31a9a353c69a85df0d02369c1994013804e0eb46a1801300420714b5d8237018a003c69c81cf00f605dc02d831101d61d4c3b9817d01fe131c09843ad825e355c0108027038a0abc11b80c506eb039c6a742d599ce351a11bc12f2bc2355a07dc12f1aae57840bb8333001e34e40e2817729d204bc6ab8d43002603ec04f8d3f05f6351c16a8d53004e008406296bb039e0c4403d805b046e1d4c3b980eb27da1854b2642d5804e0084062802f003600b49f692431f82523419942379a86004c0978d5702ee008c6a58021004e07141f883f3018a3534b4593ec81f7350c009809f1a7e008c6a5800f1a72008401381c501f6351c11b83f1232a03141828c8b10be34f211bcd4301f6351cb5d812f1aae003c69c81cf00f6008c6a5831101d6008401381c522521194236846b1aa63544208906b046a3494b4280e881f7004cb5d809f1a7e03ec0078d390042009c0e283f1018a353c07083051916379c69e4013ad7604bc6ab809f1a7e003c0bb94e91a72073c0118d4b062203ac0e280c305760ad46a38d4105f6004c07d817d07f2131c6a98d4f0a7e44cc21c912e825f027c69f800f1a72073c0118d4b062216c41fd823706ea350cb5d9687025e322c17d82d51a8d0dd611b80c30046352c04f8d3f0b62003c69c81cf01d6071415482ad1a82351c10796a705f6) (ReplayFast.packedGroup 6 0x3f637180fd16e2450c43287f70dc22d6c0a68b4d02fb127c07d414d8d7605341b9916e829b1b8c07e8b7122862194413814c82cb56b41318647065a0cec810414d8c66167209ac2631a1903f636d833f01fa190c09a8727245104d63718b3d0dc2450c43287f716b653fc5a640fd8dc61b6c19f914310d61cdc5688b770c6219e41648a6e81f710941be84fd0889029e19a942a80e7006c089913080db18f4131861e804f0c2c1a2400f8d8a5372006c6b90635002e06980fc80131c440e1400783ca4ffa002c2af0d120b92001c5690cd6102c30f40018006000469f8297054a0a746a18d571a823554341828305c10006001800101520714b4d8d472cf2353a001c001000a0c140014005804e350cb438c8b0496002469f4003800a5a1c013800101d2002c6a68d3d001e352c0038d391916002469f80030e7a1d9487d906f07d211942d6969910c1002e0038d392d0e0fdc1fa800a800734f40048d3f000e34e4b438c8b004e00040748d43000a003c6a580c700da00340018d49208e1ef42d684652bea41f4430400980120012013c005001e352c00080b1015e0714b628d571aaa170c3419054801f001c69c80012d0e0fec1fc8d4f060a002e6ab800f1aa500261088001015e09146aa93f10b8a5acc6a5400580160014b4d8d3e800b002c0038d39000259f400281c9060a34f2002c0271a8600240038d390002031c058968719160164410911521be329c39e8793000a11940398239072616b41d58d4a804f0dd4000400980025a1c0048c8a804702bc121400dad0e322c01d8001018e5a1c0368c8a8017351c0008d4f060a039c8778d3c8013092c1ba8d42800f00041ba8d4f1a8600040728d3d1a8a0d243ee8d468003353c00680011a96100400385ad2bfa008c6aa841b23c21a2c0048d53039a414469e4009890e157ca234007801235346ab80011a9610040e280670046002c9838d410bf604d469f800702ca0a5cb438c8b049650a43cc87c523121952011c0091a9a01fc0118165026a34fc14b96bb0012353403f96871916016400380011a96092c2d6904722b63522011c00702ca04d469f82972d0e322c12596bb00b2401a005cd47080207140ea81d9039634e46a98d3d090e157c29e40098002352c1f485ad1aae00246a380011a9641bc00381652d7604d469f829708ca002cb3d8d38801300046a583670802001c03396871916059409a8d3f04965aec0e293071a8240fc1f485ad03ba50a4b548d4921f600ec39e95af076a354423e96211a72075c6a940078002352c6a78009000e355c1fb80a6800f07140008d4b00ce00246ab83f71a9a441c1f88165026a34fc14b96bb2d0e322c1258007004e351c98396a320dd00260048d5302ca04d469f82972d765a1c645824b000e009c6a380011a96019cb41400982ca04d469f82972d765a1c645824b000e009c6a380011a96019c0e283fd07ea353c6ab8d4d0576441a003c0011a9600240e2814d0286121c6a983fd046e353a000c009038a0004051821902fa11940a68142800304d469f8d4f047a059414b96871916092cb5d8009038a1ca41d98d510002001c17980231a72050c23c815101f6354a011c0012d0e322c0b281351a7e092c14b8d4f047a5aec39483b31aa207240118d3c800f04d469f8d4f047a5a1c645816504960a5c11d90fb0e7a1e643ef80012d761ca41d98d5100da001c442839d1a7a11940a88d3903ae354c2018d24800304d469f8d4f047a059414b96871916092cb5d8009038a08640be846502860bcc000423d8b6208da0bec17d07f208f46a9417d9a9e059409a8d3f052e5aec0be8236847b353c2019687191608f4b4b8418847b353c0b281351a7e0a5cb438c8b04965aec65d82368433353c10c8237801a355a10cd6871916059409a8d3f1a72353c14b824b2d76071465d83fb02fa0ecc232846d1aa2354c2ab8f24841f135c0c74135826a0adc158832c83bb106c68694ca826b01940b296bb2d0e322c02c81c51a9e441c6a6807f026a352c1f983591aaa00346a28d57269e1ddc64c830d061e0a6c2d685bf1a8e34e435f81d5222a444c1cb839d10e60ecc1d884651aa635446a496970df6113a09acd4f00ca0714200813482cb350c6aa81650d2e353a0b2cd55018645b46a7413184320912097c21125b503f614d911481f7073469e40a787d23532013cd3903aa45f2010c3e9244233741b585f10d161862006c00d01c2322c0138d431aaa10143408d45014e03ec69f824b052e5aec09785ad0b86352c0108d510df617dc07e87290762169c6a440fd9102354c0078164804335542e18d4b0b5a00340708c8b004e350c20286811a8a029c07d8d3f04960a5c69e96bb01fa01cc4b5873d110243ec6a9823b06920082097c00d1aaa101434091b681f702bc2e2866a801b10146aa81c50262009c6a182971aaa03ec6a280a71a7a5aec3408405025e354437d841f0bea155c2d685c31aa6352c44081cd001a11b40b2c1571a7104be6aa8d45004e350c8e180a71a7a12640978c9f080a071409ad0db018904be15d812e81f710140e280fb1a7e092c0ee40a7880a07140b280e51916029c12581319a7e03ee15c85c527a9029e09a8d512d761a0420280a70262350439e80fb1a7e027e15c809e826b03943408405236504c60b28c8b080a01cc07ec3b50766)))) (q (q (ReplayFast.packedGroup 6 0x45b620583d0a2c7005489d88f8a2b7276c1698a50a2ab189488751498f460d3a8a2c14101fd44d689a878aa2770cf4a3251358ed203c2897c0c923c944ae2168990a25307c4a31511f8fee263a87ec4fb24d543ee0fb925e90373f5440d86c506ee129c3c9854f03324eea87cd01f267d43ce5f4862717d9048608881210065367e0e38d9ea1df18c4a544ce78c66339a4adc6d112b51a2e01d868a846b07b411a50eb87f25ac2870c6252bfd43762799600a1a301f4b0750cb8c72573276ac02d1da909f62cb827ca18b0a1486250c9808e466a845c5e92b9d001607380049ccf03447335089819257aa6d3c40b1b4d418e23393f683b706a40ed50558c764852824c6392609410e2169604a063036c929474f84261d3a815d0b72a953b363138ecca00f0cd4a764fe18c4e54627e2c4f727c93e9e319952290a718c44294f978c4e50927a6c33524cd3ba6319938c9dab006c97d4ec5823a54f2740c639259137a627c928e9b0b189c8b14ba589f236125cbcb970a322e926ecc0512191367e065964a81e3073c0784d6f84e257ca107c1e5260d06c60f380f50362083a15ac2b50c2a49c26aec6bb063d34a66ae8d2907660ebc6894d5d9fb23edc1da8d1c8a731ae429c4d5799fe470c7bf4d5586be0e1a6a9c4f906fa12a494c4d51824608626a7c4ad0a8e206c40e882710ce43e49e34d4d89f218cc422468d83ee1a32434c4b310d243426a5c5192b0d352632092289a8f14645ee4d458982432a6a1c6db1f9e4ff46a0c2b919312f760fb8bdc9a7f4d7c19646738c5e19ca69ecce905a64bfc4454d3b8d8a4a7a69cd01b028534d625f90b29a5f4c6c3764d25884e4e0426781012a393486325902299cf13f4a024cdfa1aa1c6a5e8cbd12215327e3e886508ce319c41a64c9d895653f2645c3372ae130ae19b872c90ef21dc4c84c05897212525eecce917a3502492f4bcf895658625bbc42f28ba474a54cc63129d52a3e5478c610c9a318a547c6490c96317a4b5c07900b20324a2249638646577caec495b8b064e9a4a4c3390116140481582809287141c0c29130910b1b0c3628b8c910318dcb1c45318c5a19242988cec90f3187c30c82b50cd5123e21793870962149c91b83612996123c0a28572847713cc11d48778ae241242ba4873863a0c7c15b813090d310b4968845b00a60e1c1af81490925218619d8396906b19d4427884d104e407ca56859a905f085c86e832c90333f1417847ff89363b523f3c57d0d564e4c30d47e5864e1f7625d93668f4f128c818400d801a176a07dc49b01f51e968df91ec8a8f13e42a34799884a1b3496046878d0e3d323cac1c903f51a1e283850b128519f6343867d0e291e4e3628d9e8ef3489c1d2476d951e1db41bb8a7e8227049408988168eeb014c8fa476d86fa2a3a3b5c3db1f4d1d5e06b80988e531924a6b469787fe0f42345c3b52b6a44aca1c403981de00e2333c1bf009606f2327c051009a07022efc05904960a5c86f45d78eae3b1419645d5a5a64e122e4c0f5031d076e07a81db031d14e691383a88a6f10f421d903a8a471c941f344d78a92206426644598c824f02229c82f0b35113e3139374883b1bb41699154878b04e47f043ad8cb647e21d0c37d06b90e5e19192ce86eb04f425c830d047e0dd421b83a109250dd6191832100a2011c0b843218066043c8a743118a0218bc396430d8646433a182c585286d0bde27f8a0885cb302428c8c2a85c71aec18e42d5aab2186a158d30b0b0620d211dc3c305d21342097c065025d086625a92d083bb0ce431b92b682cb0ce431b808b0a024b5a07ec6bb03ba086435d86e103ba03f40b2823b04da00a499390db0a1a1b6c378886510d6209c39b82d5185218dc158818100e50b5631a81c48563248c8b7833f07020dfc617803304d219cc14fc6472b6508ee10c823a84af10ac92a416581fa1aec370932703ba1434094845d295e12641b986f110ca209c12b8b0d044a05946148ced1859095e28686bb0252117424c823b8de208e6215851d09e6451207ec6bb0dc24c9c0ee850d01fa16b4602812908ba52bc24c83730de221944138239160208940b28c0f19da304a11cc4990de221bc3e88863203e257c4ad826d005217e4674910b066a4ecc32883fd0a420a6c06982cd077d086624c90b283bb1b8435d932704720774370821917d24c5411d86f08433089410c423d83020ccc14281ba84331b8407e8219047a08e427e86b92b3a0dcc2d5863b0051086610c8af2847b03f411c829f047a1b8435d932704ad08f637084c70a6a08f214fc6e10db63f2a11ed14310c61ffc2e486e10db61b1c262823c84af450c43287f704722f74a7f8ba4847b10ac28e888308e20bec774423b97d24d5461442398dc207746078a9904720894580423981fa0cf4363833529ca08de96387ca83bb1b1c83186e101fa077411c8809104e08dc11d8b01180a08f433d8c12847b1ae4131806d06420cca11dc237093e1094378823d161a147411d423d893e03f43638165047a1474a518c2c847b127c37888630ffe109436086c7110611c417b885d0b0250848a28c2c846f1b8411b423b89e2451211cc237179e042a11bc6bb264d08665e791bb1519077637081dd17a213f405341dda28621bc3e887f701fa05f454681d5867a56320e2c6bb025252bc0a6c3730b39) (q (ReplayFast.packedGroup 6 0x29661c851518910286203961720dd008e023821120b6008c057934f01421b8c0548061244e258a050c211008e008c82d80af269e038405085c5014a0c8c17881611fed045e82a8f5e814b011c82d80a1015e4d3c2e785c50422008c06e84990dc6038405480610646499c7d886bf20ce054a050c211008e008c82d80af269e1b8c07080a901ba0b1c03092430b7e02840aa80a51c06045c054849925c61b8c2d682f3016202b40998dfd1d0a0ebc83f82a11d2d04ce054849925c61b8c17980c7016202b40af8133054314f480d82a0826712642b9813308ce0fe45cc895f075e3974711415f85e615042a2853d026738cc7fe8db108d60fec03c8e5c822f018402382110046416c05480a50932380c97180e1016202b406e8e8b022e15042a2853d1fb5045e023905b01c23f7c06e8e8b00ea3cd403080af269e02a410880232486029424c85bf022e0fdc7e882a706923e7208bc061008e416c057934f0152084401192431c06038471480dd1d1607241638da500f2016c05085bf0dc60bcc06388210e6244343c380ed1ca207ec6f0819102be43aa052c0a5022e011c82d80af269e018405482110046490c2df82f301c201d406e82c71e6a36947ec8e8b02c237843a4826d04e204cc77e40a5808e08440118323008e416c16380e11b1e011c82d80af269e018405482110046490c06e80c701c20bcc37185bf0142045c1898079014a36ec74d80ed07f61cc40eb8e9724ce3ec493a40a580f20844023802305e6416c07080c700ea07240528f4b1b9e0fecafc40a580f20374108804700460bcc82d80e1018e0b1c1ac83fb014a09b413881331e0d0d660e4873101da3752189c06902be05846ab41558b4e46148a7411782aa380c02382110046453c0af8e16814301d40508eff008e416c057934f00c202a41088023248616fc09980e1058e08941088eff0dc6453c177811724d63eda153c211008e008c82d80af269e1b8c06e83130eee136c0b742a1893202a493386bf1f62054e80792fb1f950286023905b015e4d3c03080a90422008c92185bf014243240a981332b660d641ec415380c2011c108905b015e4d3c0548023248616fc05090c901c201d406e81332b660d640a982a105363bd20a9c2f3058e35dc15f8f4a8267011c82d821100460c8c86480af269e1b8c178875d09b63372050c061008e416c057934f0152084401185ad02a60a9c05080470422008c8a7815f02c23e2a052cff91d3636d40b087491be1028605280a105e611ac099876f0fbe0e741aa8962854f054c030804720b602bc9a780a90422008c9218d7d01421b8c2d682f301c201d4153829b1ab211ac90a83af1e423cac3bb85a7022d356614d804720b6038403a8f4502ab011c1088dc70045054e03a8153054e0a6c6ac8dc9062605547914dc9808e084401180751c16371e0b0914e9ab3054c14d82a700c2011c82d80af269e02a41088023248616fc37180e100ea037416384991b8e35647034dc785360a9c023905b01c201d41898f2082a701d46e38e0f02a63c6a6e3c2991b8e372418981531ec13726023905b015e4d3c03080a90422008c92185bf0dc6038406e82c71c4235663bb86bf02de465426d83631ab1371e0aa81691c3935f6136804720b602bc9a7821100460bcc03a80dd058e589c1ac8d7707b30f64702815302aa3e2a6bbcd7d05420a6c72d8d771dee1d240b08dc69afb374c14a8f091afa397c0b087491b91374e7a88d891cd605843a48dd29c0b01d41ec8e0486b3011c82d80af269e16fc10880230dc616b407080b1015201d4030835907b2380c702ce05052a383a701c04704224a6401143d980ea0a9c150829b1c060c4c7784359814a0284179846b02661dbc3ef839d06aa0d6493383d91fde0a847804eff9dfe3cf41508ef29dff0a5414d8efea1d740a435f507f83ae11b483f90ea9abf01e403f8d5ea21b01ec88644db810e1afc1b691948813136c2048e0ca053020c81492670b913ede97b8fb6a53f1b7c94f45fd8c9217f297dd2750ae54bde6d283db1fa14b8ea2a8fb0a5af315c61b94f917ed4b2616282d316694b1e36186c517f135ee03e807900fe35ea960d00f08c13ec63eb8fb0a56f05840b482f0a53f0c9c18e5299828e453a3d3c6cd0f4d49be19b92aea4d7021c7178962a4cf1afc92ac43d24a94966102850b0379495621d80329c5f0db49694d599ab238ba929c211249f4d1469f52438dc608442ec858f12c548fe19e8337221d48561fd96b50265481656382cd14c947e6208853ea3db1b8c18a8d3ea0d3114483451e580da102c93d51e389f251828e6c4150d3d471650981f7176d15662ac80b1015a11dc29e51b78c7a1654130861aa357098c8d551b38d7a427490684e2a343063421e80fea33b11a40784aff815a2bfa8cbc4ab09522b8a011c02320b54656030804525c5464628084fd1409463e2808a0ca31b12942558aeea31710d424851899f2256fc75e4eed89fa49ba2bcc5791dd9461635f845123e9045e02a821100ca021417892db022e47d28c1c07d052a44526bcc07d00f235e28a0c2632b65114e19a8635058a114a849c6330c6e2ca23f0d141165218ac62c43b7893a424c3f083b6a2fb18bc43a517b8ef2178a8bac6d10a2a1c72839c6c320e5447e88f8864883f101420f40dd81ba44225ffc62917fd) (ReplayFast.packedGroup 6 0x3d16412883929ad3cae6dd845c9e47048c22f4f2193e613ec59e4a0b8a0213e45054f0988c210cc2188223043a00ca6eec0af20b9344e6ee8d129b1f363c7be83db1ecd3c1e888857a91b704a415388db00aa4f32780c4ef21313bf691693f29def1af48bd4ef583ca5362778ca15093e281a150c6cd228d036606c8098802b00541504ecb802a4b020a9c01502a53a6e00a90289d3300549334e97802a4952735c0151f61398e00a926a9bb300546ec4121802a0482107c015041d258e00a89628f4b00543d24375802a0dd2182c015060914de00a8536864300541904817802a205a54ec0151539044e00a81128bab00542ea43ad802a0eb272fc015220d397600a92da9cb70054ae14e33802a4a32710c0151f81386e00a95509c2f00549c84e0f802a53820fec01503f9382e00a915e9c0f00548124e05802a50da701c0152a9d37f600a8fe89be300548bb4de1802a4f126edc0152205375600a93228fb300543ec4dd3802a4a1a6e8c01520d5373e00a92029b930054836487d802a21f26e3c0152075031600a80c4806700540194dbb802a403a2dac8330b6936d628586650a4609f26d8c93b24f535f6313862d179135de31a862d15d535a683785e29ab34d8c35693609aaf333c506482d89fa0df405e86ab0d5a20b41ae4d538c6a189c57442f789e20bda6a2c62d2b8934ee2128f969a4b00b4a084cb38c662efa04dc09b275e012c2304c9f826e46824d8d45d02524bac4a145cf8a0e173a012d5d1025200922e7c015030a26c494a81250b9d326e2fa92f896d72e541be8bc09603005492a95c7006526c60c2864f259644c24c8c6bf127700548df4939896a4bba499c2cd14a924b611189249253023c8d5429f84a60a7a42bc8570ce51ce609192ee8a9f1ce42a74925802a4ba494a825f24a9248e19b84f528b10c1e183821692430054092956c923b0ec47654919884a34ea489c5110bc1243e119830091f70f9c01448f989ee145469248e187623a2a46bc2d32c6d23062818522913b193476647998a0a4a92357c725272d02ee66c8199193502ae26383d080c318f438a40178c52451a00ac0170646005c00a8061065224e2030c0611226005435788f90d9e1bb4432886b104e1e7c1128925057a005446080ab2d1a4014a2b89291a1a24b2030c01511f2018400a88c1290a0b1419a80b98d9e1bb4032cc9f10dd018600a88c10d5e23e436786e900c21bb44328827002a089449285f328ae04d44964061802a23e405d80b900ca01841a2833d1e4d1abe00a893311f21b3c35789250c5a23043aec2d313011abe00a8933002a23e4882886b0e6e0894806948488931b3c8a3439d866e140471242fb8dd6339c43242f9867a1ffa05ec6331aa5019e280862f1c49018e3199630804b156ca03401780ce005c6598123196604048ae8ddb004a248c7d684f72522046c44e81f70a9d00966ed915d1966040400a806300c205cc08d84990972227448e84ff0f31005e05c80ab004a1abc0318065004a0c6419d801703e2019c8ae8015040a2c0444e891d017a0cdc9444025802e07c4033915d002a23e40128205113a0cdc74c84990891009605c80ab2272082a00bc1f1002e0dcc033915d002a0be447c8123073a126425f84b50dde248c48e802510da10bc40f92f112410be600b837300ca018c6ae802502e312fc4c84025817202ac3ae401780ce02e4055806500c6005c6ae82fb11ae019c00b82fb00c6019418c833b22ba01846ed82f9004a05c217ccddb03e2005424c8ccf113a418419b84ff09720d3c17c891c91af048caa386af999e082a17dd15d00c601846598173004a376c25f8457023a248c73781f711390096ad3806300ca357400a811b279e227448e84ff2b39005e00a806300c2005c492802502e6018c03081710236005447c81f100c601840b8812300ce4574367889d066e0bec8928449817a1abc288916285f7005446082c5044a2382012c01500ce457447c86cf09321bac431901f004a12fc25a8923292e2472012c02503e2019c8ae801511f21b3c24c86eb10ca1fdc6ed82fb098a2474102941709fe227217dc06722ba005447c86cf09321bac436881f09723c744914025996600940918dda804b32cc080806722ba005447c86cf09321bac43287f708923be421289230972247200bc597002e42ac6ed4017802a23e405d80b900ca018c012801708820e247588e1105f60d147ab475da2de082a33ac4ff2cb902f605e84ab094a24ea05ec91d093e2462033c8fb017602e43ae83452526019c2f4833d002a019449492611181019e05e9293002a24cc492862d00ce442c44587372a5e19d2033c06700ca191c32586491252374449640bda52602ec05c83450eba02f405585eb2a7e0b9c46b866b067a00545b548d780ca243c4d888d7067a498265dce0f1e7a11ac7a84b6b80ce01940308f0b1ec23d6467a8eaf05a60b0c16b8cba8ebb02ec05c8345002a1d7447c4b0180ca433a3c3cf5f06591dbe28485708ebb01940318e1a8e63048c9d845cfa4aa136e134833288a3014ca874443a20249ea21fc42f202d0f6669695a91fb90e76030844286b341bc66e43138dbe3512153c50d08c50a86aa084511bb1057e5b58b01093e2bca0aac04520b500060008197032a36ea000c001032635a20a9c0831cc504ce2818509087d))) (q (ReplayFast.packedGroup 6 0x2d2625484a3169144a62809128a7fb140427e8a1ea25313f489453f789fa4fda611c62918454fe60ba80f302e54fde2808a208cd3101433441e583ca44029f8c32d27de0d120b7d16b02dd4f9e14281bea7cb127c5ad53df831e0cba9ead4b72a11061e43e82f0827f10e409f818701fd4f3627e84f317bd3cde27e93cc85cb0b9428a8f36a707109c9c14ded89f237b29e6c50114394f1e19b8335138d4f1619b833513d52d465b984a916a14ece76a8dc6a75f13e427e8b4ca74f2484178539183da07a424a53858a024e129c6d46d29354e1627c89faa70313e451e537589fa14044fa535583ee45429a7c8752693221c41c94c693ab14044ea53458a02290299ec6370c522caa99dc5091aa14cbe1108dbaa64714340948ec108ba10cc6e3531b8c6e18a457453159aa62b943158bbca60f14042798a348cbb142433145dd81b649fa10cc1210431090e061865d1b42090c34e84010bb94c162798a2ea5ff0cf4755c4ad1d554bde364871a97934bdc5e4862b15d54bde312863115d14bc62798b4aa5c7088486d947100aa161437090651c414b6e32082910cca49fa960c4a509562f4a952c7252ca92ffe3178bfea52b013402881c2a52716149fe835f2975301609e8c04a45b10e491652919d2e138a946c4f909fa2faa944c4fd09f22fba933cdbb24cd4a1e0ae8570a4fb436c6e3526ba1b6462a45cc401080a22e220fd2c5083d499e090954685ab4d7c16a4de584d60aa46f252638cb24faa122c2452ab2524a92ac6e30cbe09042ed5243a9e212a4a7d522d8dca549a90ac1f72aad480e31b89de947713e42808a3aa38b18dc4f551bfa4fe0a428cacdc70b1238128c5c22112c5461628c9542a2f7162c09051778162030410551718a121c9408e8205097e0a9c2bd8df32ace070a8b1c335066e27a28afc3770c6e4d8a807c62907864cf26d7d00f2535200e212851909ee200c6368daf020204aca0f515d8676370669f8dc085c700c400f822a82630b8c098416fa8fa30a2022c16f02e60114822512ba93a2ed2894c4f3143144960569262a21b10bc35f5107866e591282ec341068603126f8d05d1be1440e39287130aa61a6284cc591213143ae29e81e709d1433e314863317794326024816ca1331af42c7812108b9374693a853f1ba2598283fc0c501aa105478f506d9736127c5c6506b9242070a833c7250e26158c34c5061ac8a55fc50c505dac0611727f9c72511a21054b5e8ff2a0771c4c388869aa053410c25883872255403e93e9406929318dc4a44ffd8202453a157c4ff09e228ba006c6e3055a0abc0064115822a00ca1c7c62f071d3fa674b85d49efb21f48a74f61866e3f527a5c17726253a9621b8a9c985714546518ae094134ac41c5493586761f9a498c50109e628223d4c3cf00d90966323871e848f49cc5de41799e9605e47be833d2286408c990886510de0ff43e88c2b14260cdc92f81f303ea19448e28247172614246a887311ec1091e498893505361d6440a87a90c8e13fc7ea942b1aee35f431387b904b256b48db82630caa17dc1238ea49857450c43787d1067a4c8428890230c8e219c43286c10c5a192c3248c2b0e1613b48a486510a860b341698ffd1fd248e480790258a02277a807d45d21b636c43988bb49fd33fa44ef84f515c13fa67f484f5175256b45d54ffd8e1659947f48fd514ed30ae98e8c2b13be3fa650795ad14213df65df8a0d066e0cf48a1902310de191c32586490fa22eec5de86511ecf56b41668ae482f33df486d81790a0e06140128fe882f3450c431901f1ece04a41788f7d1e961b3c6748ffd175a4cbc0bc837308ca0a9c25f8b969ffb450c431901f19d20cf4a96851d02f22edc8588ba082f3450c43187bf203e219441381290d9e18b4650932f038a40cc1b9857d0d660a9ca57909502f210b4218822d29762e727b3cf7d1e96450c431901f10ca209c86d910b0c8e3d9c5d68b9309e2515c5e48f971aee2bac19a8e249f2f088c7cb4f6790c6407c8858647067a21bc3e886cf19420e2c7fe8ba9175656b457083351ecd3ff6367833d10c6407c1c5862d2216191c43787d110ca209c86d8ffd0ca2112416984f114ed3ff619a8ffd1ff22b727fec2231f2e2e447fcc37d0b393e5e96581811b613df67a5833d1efa00945d393210a2a14747cb8bb09efb3d2c19e8bbf21b62e347fc8ba70a0e061494d85332a123df40f695170b9e19245de4ff9977e1b04278931d15ca29fc8118e950c8e19245dd95ad17793fa694d8fef0a6654247be81ed0b9e09f27a5cb45167e18b47a5839d13e53d2e59f8b451ff23d2c012c42f1946009429993269e9718b47f486c9025238947a5932f06e612fc1534ff9967e2d1459b862d1fd22e227f7c185253624b40f695089fd31b2419a8ac91fd254146974fe98c8e192c3248b412b5a2d0a7ecd10f2252448a7e0c51110ef10b428488769f6f12c48954877a70e12c443b4fb18a4e462a7d6c4bf0e4a14242ba4b99879e18625cbcb970a2a14745cc4f97a1622e6a7c5c2171cfd3df67e5811b040a06f25c4c4fd1c490bde17b8b8914093d9e16686509ec32eb428e8ba09aef35dcaf48bbe9de33bc45024b8989fe13d45c44d699ad249227afc6c322e13526913887e91f7352428688fa9ea30c8c8554f4b967a13bc59d4c3b97822e6c57286cd1875) (q (ReplayFast.packedGroup 6 0x12640af804301fa224c4b8952f260a11224b8c337066a278424f89e29127126409192ef12e218a44494971866e0cd4b3184a513c5224e36786ed10ce2194360844912621294b2294ec82bf1d8400b889302be490c19a844900524a2a449c0fd002e126436786ed10ca202409192ef264640dc96040fd8ec2005c24c86cf0dda21949a680fd1126010c4b8916b23d63cda4b8c8271ec22882021c2050a16046c92380430379224e09189710a1251da07ed34d0d9e03f23b0c225002e1b3c3768865104e224c47e876118763174a9783372252288624f8a20a2531b3c3768863203e5434a124c5da66225c261dc11b0ec249640bb82050b52224c36786ed10c6407c4328809104e501ca2b950d25ad224e00b86410ec253ac332965922521b3c3768865104e1b04449849f220e288633d8a2691271b3c3149147066e4cc450e40fda66203f23b0c0170d9e528407ec6cf0dda218c80f9522802f224c62e91a1002e03f427f86cf0dda21bc3e88761283e07544ec4761a83e27ba07ecc5d1126005c8d080fd0d9e1bb443787d110ca1ebc5108c3b0ec2075454947618e0e1c2c3b082cd033a0a0261dd41f15f52886a0f8a20802f468461d8017260b1c942769396a343317444980fd0d9e45ac31486cf0dda21943fb9147263e3d84b3194ff13c545aea7d89e1228d30ee44980fd18761b3ca518f3698bb089400b8c3b18ba224c07e93f698bb13b43314c3b912603f461d86cf0dda21943fb86c1220e528c51394ff141930ee3678629228e0cdca518a1c9127005c4498bd3840a046c92382250452236e04b80af24e24a8c1964893802e081408d8893269a03f436786ed10ca1fdc374827d280e4f348a38c3b290a34ea449c017040a046c28581bd02ee03f436786ed10ca202433194072946507c96b401781fa224c46d822525161b3c37688650fee005c19b833513c2278ca7f8c5c91b700a4112889381fa1b3c5e9934d00524a2c46d8893228d2f4e5e980fd23424a2ca4d86cf0dda218c80f833722d5468607e8bd325161b3c3768863203e21943139147066e339c50d9497142d2f4e08d80fd0d9e1bb4431901f10ca202486d8223043a528c7658bd302ee0cbca848333050a001a5e9ce15067a2f4a77ace171dea00ca765ce97264d38565f494f918512f4ea4b8bd326da301a07ece1501f90a9e2848123040a522c1534e158d9e048c28484bf08c60dcc9969547086610c493e89718246551c35d8509097e118c39885a9260a4fa446dd34d22c6451a2d4c4bf11b5010e02194d284874df44b840fd8d9e1bb4432880901fa53f481b8123044a436c114882f0442005c37484ed1d823b2c2d085a90b4e1c5439394d70486545c3238e14a06f048c1128337066a22644f189e7211a05dc95f915913ca14148d0950e81fb03f481b86cf29de517c00b5037866e1b3c3768863203e40dc8b5ca27292e5082607d58d163103f6367850d2712048c3768863203e00a478480fd06e64cb4607802522d633a207ec6cf0dda218c80f850d2712048c78486e927d21b9ca4b80fc9de31ba450b84a51de154be9fb8448a5831b3c376886710ca1b0431496452afe112427c8a2c97b32f642528b92a0db4b0483653cd840a501c9e65527823a436ca828120aa47548c60784ad1735548e2529497176154761e183ecaa33087472e550f9d82371a81bc709206d541612f94d186664fbc2e442a78a16081425f82a729a24322909c50b040a047425f81bd054e4afc1c094d1242553f61128028a77310bc9dc88708a8f14642a354ef8d9e528aa76d57f144953ae2818662a9d318cc5fa54e5932a49a445b495b8466256a77ac1811dea5422a02d405186553860178ea498af315c6508c50a9bb555c58e4c2d985a20b461a54d9a98e4f12a6bd405147552b61d88d02a95318dc27e8d5986ee3562a4ed57f17c519d60808674a93718a422449e1866e0cd44f0546d8a0255fc4fc53a5866e0cd44ee4c5dacc6282c98d946c855731741668b2a801b0aac00641798dd205e27cbd0db1f2d24969d289248b9f4e942e7492da74a24b2416c4a91059473639291cc9adf03246b74f0189463c02997d389265d4c8e9c49322a5cb141c972506986c641a276ac02f1da9357e03d8d5ea58f1b0496343758dc20dd2a49c6c30e59437e02c90de86a313ec1a848698dba21a22efc0d10bbd0ac632682b089af13bc26b41dd8a0207726a1c5e71a85461e0699186a84f13cca1348518c6621428cbd1972ac93f163138fc49f4f13f47d34f4d89f63d325adc4f916b5465eab59197095a2bca7f8c7091b5615f42c28ff122c534ee19a8af49127165c3858335066e278c4498d3b13c1523619a833713d952161bb94ff0722301aa3ec6bb1ded51e63858bd704ae2f8aa23cc1904ae30d29f4c22327d14fdea2393f6a8db4d842249008a8cb2fdc7b08a44a6d74dac21a8a9ca8c72fb427d8a1ea8c30bbca3c859ca8bb405ca84545593fa13d45b3544d89f22dc2a23d37529de4ff2a22c50109e628ca9c0c501270150de360872d228e20a435586cd0d9e16645ae542988b6118c2188120a84b0cdc51045498a0e501c97281f1012215242888924a8430cdc51c541f8c92545aa08c4fd09f22a32997c129295e08a499754058c9a545a9ffc9bd25da269a9f2c17327f25aaa982c50126092d265a493e51699) (ReplayFast.packedGroup 6 0xbae76093b2829b02f400b82eb05f652340a68a43060613fc27a8bf50e6230d2181d34d0891053605e801705f60534175417da91a11220a6d48d0d9e1bb443787d110ca1ebc413934d02fa13b4181814d07760ef6ac682c51acd0eee4eb84ff1521053609184bf029a118a181c9ed09fe13d457c873116250bee17581f9817a07e2175c6cf0dda21bc3e880bd002e064c1758a43164a311c0fb9151157505f6367817c85d7523436786ed10ca209c175958109da527c17d94631ec213dc51e42fba15610bca3042eb8d9e1bb443787d10c6a4e3487d8b1c832702f4014417d8dda219ca494105810a02049b94103831a0cca05ec225002e02f436786ed10ca05f417d83bd29d21fdc40493fd066e18cc2148c4711fa53ac61a8433020604144cf89a110de1f4443187bf203e0cf48858ce924be095c32883fd053614840fa81930462497418182eb077510ce4c784ab219d10a636786ed10da207c0fb84a91e390ef600b80bd0d9e1bb4432817d05f60cdc9fe8e2485f7209c5218a1f047b18cc7fc417d8d9e1bb443386c1044a05f419b823d020e1cc44be89a32afd08f6112823d0d9e1bb443787d10c6643ec623423d866e1404224417d8d9e1bb44328827044a290c319859d06f22842083c50902463c24aa3843104460e1a05ec6cf0dda219405e8017023649642a0886f0fa2218c80f87f703221ba408387090c5e05f419f89bb137a061419e910b19d2194461f834f07fa034c14d8521239505f6319862311fa59640c294e9219e327461a4107844a02f408380170d9e1bb4432882702364964102817d0cca491c048936910c6407c0c0821d00663a947fc8c5682fb42d40be41078d9e1bb405e8017023649642d4810709fa49644328827030a3fe4a23410790ce1b04083818528f255fa083c18517c502f611280bd216a005c36786ed10ca209c0838c4717da18cc1be83bc820f02f400b823d0d9e1bb408d90b529d212a44d184f910da207c2a48106847b02f400b823d0a66041e0838c2c847b42d436786ed10ca209c0becbf5216a253c111821d203a383ca708bfa817b089436786ed10ca1fdc11e8017017a304c0be8c46817b1b3c3768863203e02f4a4b8c18847b089436786ed10da207c00b823d129e2fb45eb84f90946046c2a48f0117c508f69c4850d023a1b3c3768863203e005c11e8f0906e610a417d849921661aec219951888534e247f7964085f71b3c3768865104e0bec1dec59d188d0bee19e86cf0dda21b440f8863203e525ca968549181508f63198c19292e311a0afd57b10c903be24f82fa807b07dcb174017802e1b3c01e80ef2676057c59881f9047a0ef4224916b0dda0cdc19a886513ca1fdc40480410956598a1dec017007a057c07781f9047a2cc425c92370a4e10d490690f708920cd4399899c83f3081408d9247009a236a0afc03d002e4cec07784b90d9e1b0439281f9077a1bb4432886310ce439c80f84290e5e057ca4d472f8e124b8ca6c46ef8dc251c42c2906500aa088471044298d9e1bb4432882710ce1b049a684290892057e27e815e8853278433d9162877b140c91b8527241a15d424a91d1265507e639284b9040a142c08d857b2c0e491a077c22501dd057e314906081df1b3c3768863203e21944138017007a4cec0af88fd03f208f422480ef0cf65434a32423da6764fda0fcc15f007a005c99d86cf0dda218c80f88651012209c08d925902ee07e433d94f92906543461b41f9a8ae54345fb415f807a53ac332815f112613f436786ed10ca0cdc40487f7104e19ec5068a2f095601020afc017007a19943928641267618a40779279089103be19b91eb143900f600b803d01de057c0fc823d24864a2c224423d847a12b4a78844909da354211ecd5109da4c6c22441f9866e0cd44f384ad2cc5057e01480ef802e03bc0af81f92516526a0fccd5109da526a0afc0ef007a005c36783370dda2194413815f03f2286c33d8225284107e619b84a923d6089450e415f8dda219c24c8123044a24e422f8373265a50841de8a2e81df005c85a823d044a1c2436786ed10ca439c4048827007a005c37480ef02be42d433d898d044614cc6148e15043a0f0c0bb8e0f066600bc7528253197e2fca0afd0b529422fa2077c03d09521b3c3768867002e42d4a50853313c500f600b86cf0dde2194431901f007a03bc0af81f92516224c8b5415fa1ce20243fb87090e160cdc19a889902be45ac17d804122c6279421a82290ec242320afc70921ce3fc4a6c40ef805200f611280ef002e1b3c01e81f92516057a0fcc12312724b0201ec0ef002e1bbc43286cf066e10a4367826d0dde21b440f88650fee1fac41383370e161c2439794210e5e2874506955706ee0fbc0fc803d1df11cbea5a82fb140910a638587090fd612d4091893908be528c1b993f5145d00f6222803d011a10a487140ef844a03bc00b90b5047b18a4224853329e903be00b86cf29461c2c4a3811b03221bbc436881f10ca20243fb804101de288461489750446555c10e81f11c1e08f475240ef82362884a024041884e263c1c894f90786133402080ef03a61cba510d2fd1fdd251e385811b216a1bbc436881f10ce251c5f4854913c70ef45ef48938c5213f42244761831a2a74a6c415f8c524d8207ec2050236491c0de92bf2c51005e31480170ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd657a8cb09f1724ec7354f1fa50e3c7a3d2c033079e1e925ccc9a3010a24ec5cc80328a2f4cccae5851697b32f6424f84ab17413dee27e94489e6f1aac5f94f1d882221e25a8c6cb0d9e2d42780c6330e193be69f691cc9dcb0cd457e4e85979619345e34cd7a90e3b2c2e448e199ae23847424ecb817e09ac9f74ea597960f0c5d74e47830a4f542e741b1a96e06c4a844e29a4e24fc264bc5010116325a713c3e923461862711c337149d2dd65ba8b350c5a2ca270ad3392bfa1a626d5ca0506fa2832303c5950c0d3596ab18ee49a673ea47ca83af1f39181e49d8607010a268a1cfc39f10f134b69139079257134660c2850708760f3c2744cff8186464a485c437121533f6600864d17f926ee2c789bb0bb10dc635d86b906e12f3e317863318b5184e355936e8c0f15a449d86130c0e02d45e74ce1ac5a58ac7134cc1866a0cdc4f84af5a12612ac57a4cbfa96e361a62ecff718ba3f1a57ac63315e932c6319863715c931761d78fdc98af0f3c1b84c478c92300a61fc37906ee2fe257ac63715e930ee2819238986f1af49ca8dba986b18d42bf8bf2985b0cf49c24c13acbe0eb44d14c0b989614646104bf78e461c025f9c6c323bd2f8e0c7950880070aec0014bd383ae391a5e7c593134641e43354b7b86fa300a593c62313ae2c9a5bac6310c6a316a249d22709250ac636a823305612d868d18454960f47f45834b5d8b4e17ca4f6c56913d92d6e6e394df0e263b025a9c6e1102e178a5a4c6c312912cc619c8b25811655e257cc6d904662be2247c48f15892c761af9080962711548eb8a428abb15746994b078b1a2b5a05dc0bb19612be61e182b095af1a4c752803295770fa49f98cdc9403295431b8a00952316346d54a439fee3f1c1da8d2c947b146453e4a2d867e0e0a510c65720923e2c6864a0194aa2a1c4e5850106723892399c7331f1127de837933919b91d867118761198127b67c888c79f9a231a4ddc6bb06e1262629a89ba885326242144621a0de52e4310450f879e143a4f1c6c51291275e001861a939b41bc2e18cdc93772e5c7c349a38c361874043893a933f169c694498f81aa15ea4c6c28506652266afe8899207d25f606480cf1ac925d67e58f7e9063169c418494f87b63ad24a3cf0f1e1a0ec46754939a9c63094600849d17951e9e3d38ce0906320c41c4491d8ae6140c93a48fd8dc6051c18f48ef85064d6246dc779244e41e244cc5c7244d224e72d836104420e223d3c91d1da51d861d88e288abb157468c4733a87e340a397cc1b0a3a30e22d4cf73287633f22a4c46d1ef5151e09082f0891f0f0c556442988523da2224c08b161510ce3248f90885333fc1d88f7488431b1442d882b06f61664358936287771b9425c813d1f610c0e2838efa85f74d6c88892fa85d713e4279850114590abe2478fb683f3374c3334193939e13c44e640bd855e2f7c27a8a1c808310bc9dc836109d1005e00b8041017a28042808193002e010405e8a01066e1b248a38637044a2b5a0c9c01700822dec05e8a0102fb0cdc280814d8c663892083c4ad2aae108480a40bd8082005c05e810717a62dea083c041002e041c85a8b53179e2d0a083c041002e02f45b08107029a2d4c24f86f110ca1fdca7f8b42820f010400b8b61017a1b245bd80ef0b522d4a05ec017008202f485a810716a502f6020801716c22dd436684a30dd602f4436410796ea20b4a7e8b7a8083064c00b804102fa041c5e993748327005c314819303f24e9471241f9844a041a0c9c10717a601020bec1070082005c0a681930e6218a4712850109e627e20a6d0b52425041e00b8041020e05f49ba811b0082081400b810702fa501c0a6417d89da1c1c38586c1097e1cc4091846306e616a4a2a8ced105251b20a6c4fd25e1041e0838041002e0534314817d066e0cd44fe8ad30cca2df4538864905a652f20bec6c90dda4cb4432882706fa05f2083c041002e12fc284812308c60dcc99d8629286e16a49d290db020d05f6a2b8b4e8083005c02081f909da4ebc9c2817d0486047417541f9829a010400b94fd032708949d24041802e01049d79385216a04745ad86cd02fa4bbc3cc849906e651d4a26417d89f252c2020c6291c4a010400b819302fa4e920c9c33713f627f441689f482fb010400b8629024605f425a845f06e60cdc4fe932d0d8e4fa20bec017066e27dc4fd87a713f905363148e24808300a400b8629029a436c111821d02fa14cc707802f1d4a01040c993c316a101063788865104e1fdc404804082fb436c0c88ecb02f9064e9f18b4e8083064400b804082fb2d243788865104e1fdc4048041a8ae2d3c0208b66829b046c9c4850d1e120dcc85a80170d921bb4996886d20122d745b880bd903e151a00bc0bd02fa053400b86cf0d821bb4433819327fa1cc4a224193823608140c994070e0e1c2c27e949c817b07e431b80bd002e0bea0fcc14d02fa005c05e81f9291a0eec36786ed10de1f44431901f10ca1fdc2a088f111de27b457c830308ca442c674925f0ca20ff414d81f515d212ac1bb839103e614921ddc6cf0dda219c360965b16621cb2181caf9160e53fc57442fb83f2523471241f983f205f20c9d387242505f600b8193270205f405e94f10d9e005c376886d103e064c98d84ad0c6e27b40fb94dc82fb005c05e819302f9) (q (ReplayFast.packedGroup 6 0x92639085f0826311942a088571cf65384a74813108ca150429e8aff1ce504c62f48a81075614f49188e71017e07ac2d881310492394aa74d4e1080639ca42bc857150a538e3408e7290af191c24c8856a9c3146473b40118eca1f5423683f900220b62a6ec2d3058a2bea146c28d05c14a1e1629286a9b3140c0d8857303b6342a8bcc0c322f1535e8e383d111820f4aa69c50d1e1152e68e383d0a96b0cb415693f09d973b2c0c79486a42302bc90854b18dbe2fda02fc05900be33e2a57c3fd07f63dda335c4050cd5527e75983f91d75050617880510442050470250c78bce1bfa52fca5f058a431a52fca5f059a2af271dd53b1c75457e50a8db915d94446afe83ab2672444271dca87152a2a84532842522bd36e616289489ac350941784001800238ec0008d611b71050635e8589028152765d0960d176d050637281410065526e1138dbaa92f0a0c4eb54958dca5482933c4fd172903fe19580fe88b7142425f92671b760dfc22d54939a12368429f548d978e3084a7f8bfca8c74fd461e50ffa1fe1d5ca315001972e4002a45c58713ad521611f8e96903718dc40d547980aa00ca8b0c6df14ee29ec2609160a6cb18c43259364a8ef18c49b2d3650fc5458621788d306fe4582a3ac21105a951b628a8ba68f53164c3d45465866e276a3d4c7a91c59518eb0e8174a35b14049804d4d8d863532616c507030a0ccc61691aca8c3044c10e8e98a84b1b7c39093a10e02052c8784f458c923d12878d42521e150f624d84a714f1206640c830c9cab18b472a509989820c4c3889099085e50f2098c6df02620c62a2ad2b11e893f9683a8bf30afe3f92a26d1c707ad4b86970871c824f14340938451295d512627c8c4a80c71b0c27e8062a88f190439286a30d36104c20a905d24e6175a9ccc425093a4e629cdd39b21dd51161bd86c32c6210842538c4aa87f18b4210543b89f213f45794fe586fa3f9209cc139040205ca7f8c3731fe14dd69ba849f095629e2a1bc6391f29451621c9144a85f18f47179248a84f38bc8245425a1ae0c7aa10c0ad027252529e5c0bf018219b2946c0c305760e942f14f1d8a2e4a322d9c833110e16ca510c58d14410a9e85a82a69c333c7430c4df9a0e200ca086c181021a06f24c8cdbb13212f4e70c8bd31bf138660e781d31c313e8e3268f449d8f3e8c2d88ec6a2f7098c9f84daba6965492616c3b9279524d6a17917b276d245e0fb914883eb165c0fa444384c656b433093f083eb110c0fa86332286219443788270fa216741bc89172cc63cda48bc4f90a02478c616958d13cd1e1e31e927304c624d2221c01704461b2402b857d04c61e1c9f7844283eb07d4319914310ca209c2ce837902f107d60fa94eb002e1b2402b857d283d07d600b86392cb219bc31993c3002e17e48a18865104e16741be83791b56245c4f0891b232207d459b541f84c64b2c9dc93ef005e063aa03c2f12c76534287cc2230c7a1b248a1805710c6407c13189350f0d407680e90f9104950161be957aa7fb098c8df53f78772094c30f53e983ee21848a440ef8d9a03ba88fd11f0de1112e1be844aa703022c9da52cd8b1a4b32890c5011e6d0efe09192f083eb1b0491f833d207a07cc0fa938122420a6c1fe83be9fcb0de45c745b39fca119c2d953058afe4c123c3c2250f0d01062828040a45b00bc91648038da6200a8b4c4f122d141fe041907e903713f440d52db815a4b6a7f7d0db1fdd2c069ca8b009a971b4c6a553e38b02509a9eac42b284d4f368f2893b03024b2a9dcc06d23ca0f429d9c4fd06ee19ca79bcf37228d4ebe070955ea6b318cc9ac53958106021c27348d1a4ea23426acc4fd0956356277bc0b1258a3bda948ce07252105060a088728ce719cc1f2917b8c8e56aa8b0c6bf22f61172895d1612255498e2c3863b0c3e498cad94bff8c5e2ffa611c71109c52ffe5ff849f18454e3631283c0a70b14f479284110d3d4e0636086c926dd4df627c9300a3a318bc8e8537594ee12945445373882233729b4c50107d90826100820907594d8e191801685cf0ab417351119b421a7a04cc09927da44429adc08b15f94d6631b8a5ea40b4b249025331983630e486e8c58a65715743408d28a63f0c7c0a5914ea63738cc74c5319815202d41739656a60b14045f952fdac7e371a97dc75712b215ea978c4b508bd4b8e2c694daa5af405c84b8490a5830cdc87e4d698b1a35a295ccc3907863162943c33504f254acac65259821e047c0194f459e8a515a925d4871d96405a0c1c267018901ce283818300e5490e0268096a42718bc31b8afa96a32d44ab451fd8c5256f25a8cb51228d47ae362885aa3bf0b1492551d18c6e2b628d1c641015e0b6c15991bea34314042798a368b6b1604acf85b4a3271af430c406386fa018a760c5091d8145ae317863714c544a662481f7148d064e0c984f509fe2a2a888c0d912b21a7a0b4c0e7083102ee0b38169017543de6dd9546a1c718dc3178b3490af215caab506186fa2fc2716c26329a136a66d486271c5940de60084ff149d1cee39d9456a02b14045264c3f97b62ff41c98b9496d730fc5b55009878632da62bcc5700653fe657e808b14453fc62cc8ced0afe317a7eec6970d313f361be93189f63186c30e859307a13ea6aa080329f3b0dfc0904f95875a186a62bce9718ad) (ReplayFast.packedGroup 6 0x4a4ca38465f8dc616142f38325218e088411494f30e1e3a642d590692a35107620e8ba1044a2b7c53c82c916720b9c32386310daa0cf466f4433866a213c42c87af0fa22a64958958c883b089417386570cbe38a21acd593173d0b9e53c841d16720b9c56f8335058a10cc36d8359173e265c3958ba10c430cf4a8694092b190d6620e82e715be0cd453c82c508662ce41ac8b9b0c6a0cf4ac692870f9a094c39b8d0d201a2e82219cb3901722e8a20eca790dc610cc3108ba310ae18ec36487511ad21794116841d17411886219891f064a21741ac86212bbe08aa1acc3591f9d18862c680312902084c310485d864a163437182f1236e50bc0288fa8886729e45cf843310ba4e842f38ba105962e6a42eca791746217456f86c92c9252845d085e5173510ce5cf84331746450c43288270ea2515c5cd47518dc629e42c282250bb62b7c116949888670c949d0843317410b9e59c88c3173e005c5d186db132e1cac59c833d14f22e8416986490ea23d5495182e6932f2e7c53c85e70bd22e6c5d08d7d12d30b4c32490d52a19230e31e858d2c4e492410b906f239e2e8c42ec85d2b5a005a42ec6e92286219441382251736215ca2b8b9e90af1a745d08a7917462e6c8a18865104e21ac3cf885715be247c93d85931ef9215ea2b8c89173e2e7431c86e31ad208b4aba469d974629e45cd866f02f217dc8a1886b0e6e235c323864b0c922e745cf858d0dc6176c2ec822d20de492431e8adf0592455a308cb15058a2aaa1b0c62926150c3e9018e2483131a0c14195b280e33d5c7578f5919ea3c2c01d82970762092c038416b8c7e05ac853818907ae0f4482a80c30162102c93194030d3908be113821f006504b6076812c83130cbc26c81890e8a18fc85380872472371a0c4c16b0c7e1c9434c840b0c22507495293ea82d7021c31f83ff06de161c82a885d27d60d840b58725082a51bcb3588711cbe06246e3416b8c7e0dbc82a83ff27d621742c3946f2422404420c842f10e2038435f822f0422396c07a80f919320c3c0b5422f8c7e0dbc1ff905527d6161ca378505045e215cad9422f845e18fc1b79055010e0d841098962845f18fc1b7905506c20ffc2c393eb28de10bc42e88710d7e4204117850511861b9c2608968931f2f744e54969844237c249acf3b1a46092c76c48c3844218fc1b7858720aa0ffc9f5946f06c21414043821886df48cca65836e90bb0ffc82a93eb09be0cba42bc685272d202e31f876ba38601d434f47518c923eca34bc1f71631125e19a944e87470e8c23fcccf002d0f6686d85d487473434131800883fb1dac6cb403599f634042658cca8013430419f80091122014402692e48013430419f8891009a015486081fd00520cfc4488051008e00d42f982e32c76163482495d320a61a5c1e88da121961c44004814f02ce0e8c2318d291f962e5c7fa42a388fe21fa01ac03503fb142c39293971122081494a41d9a7e6488434c41ad8c9e224201ac213035a379401a865b05521a7201ac213035a379401a871121820cfc4489295010a428434e865903f906b601a871121820cfc448864f06564a5402390c5132e1c3c342901101860ffc201840124e24a6c30c963b0d7a1ae4762814f02ce125c70f855d200100d686080292b7623ec31c8a2d20aa045c17190c5006a0144b1d83e725ca13b4405804720924d7c66781d915e24c2491083452a121a6caaf81ad2266031c1ec8ea10ea20a8c66c876d1d0d1d46793876d1f310a8e0e683491e623d3c7a08ead1e7633cc26283f505460ec4232875087b32bd442b41d985c61a8c34c82bd2d1a191c9f980c707b232c40ec885799c2465c19a8fe483b30f647fb81571f8e58445b5876d0de24084a92915710d607641518fed0f3e4d0c4b48250901718e430a8fdc8eaf1604813880b1052266a1f0cc6f0eae319a140c6c30c6e209c3d7884528360f841404673908a21ec42787f10ce51eee08e8205248d16ce08e96088b5f1c944c74485890a11fc838428fac0e0a3c827453d90ca218c404901f12690bd636e8702827b170c99c40cd819a460a098c13d1cf204c42f28a8105ea161c31f94751ca6538c29e41319cf204c42d785f2827b04c473c85f5027a17da2d7c131150e29fc8a18865104e16bca2b8a828b5f04c473c85f72c76343229ece7b19ba0fa42d88e7085eb2a0c29e813105ea126473c8a8715021b2c3758863203e21942d78c710c9a0cfc73d933f13961a0c73083472c8914f65418e7902622a1c2f28a850c4a450c324937710d504f673c85e5044a16ca098ce790262130c09e413194fa04c453c86dd09761c04390853c8b672a141708a55059a398217ac13d14fa39d454384a3095229e453b8e790be6169c791413da15604f453b82f50b66421c2f588c28b6739d453b8a8726ea0bd473c85f3150e0cfc8a189cb10de1f4492f83cb14cd0bd617a85af8bea39e217aca85150239d46388cd1296229e4a838a670c96109473d87bb2672394c73885af08ce16cc42e8e7705ea4724736413d9cea215c09e9375150e1b6c5fb485790ae230e3b683831cdd215e2f28e78827b215c09e80451ce5215e53b8cd1150e31c400b8a67150a18bc27e91730886295229ec4171ce504c62a088c308ca04c473a849b14ee146473b91250a6a131c46985050092359418991612132))) (q (ReplayFast.packedGroup 6 0x293427f84410d861994526833703de191c45386330c263d7a0f7c7250c8259645fe86c515ea07bc209869f057a1c54b2a84ed187a109c575887b101e529c9398c5f2006409a0f7c64115ea59645fe86c50e4a26e41f282bd0fb21c54b2a84ed187a2bac213887b101e0804a53927318be409c81c81770a2214740f7813b18410f963208af52cb22bac1f24af5866e4d4c52643e597fa2f1c1bb84fd0d8a1cb443d93bb0ff21fc4044948d07ca46ac1dc8c5f246e518a575c6330c5231548a08c5e95bf097414847a58c86098ca45454d831a1e92289c4fb034e04043cc92f1187a308428984a10a992a161b98fb7114d29e66dc8ac2945b1e1c62f4a13a2f649cc15d8f96940f002468644d78772135a4f1c6d30c9252ca42ad0412c6a105c8ea83832bca21544d7499b819e472a2a4cf8f0a9238723b7c5a70705103e5b08a4284131c942b88209219a536485e4209829e1c7c39285710a1615cc0f88647142a08245e88b4684131c943b7871f029e2e5436285710a16285419b8a870a0613b42b981f106460bc40ed915f06660cbc1128263067647f4887414f8e4a1dbc2b9820901ba0e0c0a789e284131c943b7857301ba08941148b1310621794995840f133608242eb49e393c60e0c521471f8ae6281c39285710c8e361c8a7810f01aa1c7c1974a07802e281c0428208940f005c32d93f093c70e0c2f985c32655266e00c802b16260e143cb932a829f290c0a7932a900b2f9c1bb8bae829f04f43cb93670dba10dc0a78490895f119c1d790630fb620142574997898e14d21cdd1fb07363dbc2d88eb0931306546ca49379c32138a497cd6d1b1a32448b28d8a923f00bc01894191d9523e60158ad6918756cc66e90532c450bd625d82f4913b1c8c80c487d8db6530a3f1c6310fc521661818bcd10b2284c44e833515d6089443e489d86062f348a1889d10de1f4454288591426089457582c50ca2333c5a2489d86062f3442c8a1310fb333c0bc485986062f3419b887d176e13ec0fb8e2510b245245df8d772b4235f243ec87d06062f3419b8e2509fe13d45c98731175921f66598859844a18dc5754835842e56ca40ec51d045910ce08e90bc86070c0c8608a12860720745db843306062efc3618937065207dc41a8b4521564b045c98d7d1aee1ffc7be822d0b26242a41ac81d176e07dc27d8303177e1b0c319923e90330ca4a8d881925e621f240ec4c30e460c0c19490870e02200636d85f08e930ca4668443388660cf45a2447188561474423443386761b7c193901b259e0c740958803086642ac5c94433976e08b428c86d3093610944c4847125362004509881d2a850c0e219830306761b7c194831b063a1d24401c14b05e11d26a618d3e860710cc36f832906061f9425d94c3150a2f1441a86d10e3a223c3e8958d044a2baa181c43320362edc1169137111a207c44787d10a321b7c179832910b21c041898a8509322e4cac695430ffe5274636880315d61d2450982c7060614d46c948598866406c5db822d226e223440f888710121fdc28c871110ae2e4c24d87ff18da550c0f88101142623e40de81851759215e19490aa906b14443888723176e146428a822d175a1b7425d8435091a0fa4271443388662d123e9c6db218d10ce36a8329126e430485e90ab150a284c08f810f044a2e4c19e833709fe371c7198aeb0d8a242c16291bb045a502c81e851d0c8e2f247d78bac857316142f386db2976326406182b9074a3f3a1acc22d0da60d6432387d3178e1bb4811886521ce10ca3e9c22d0da61f4c5e08bbd0dda219443190e7203e433ca6347d386b215a4323822d0da615fc41a95250fa640cc28e8d530c4e2eaca758bb4906b2f2ca2a875086b317cc1ac869d86463e42219c33b1776566c5e14359845a1b4c74286ed10ca209c1ac8bbb28ae2f0a1acc22d0da63a14376886d103e21944048827118e17cc326892f177a3224574835906761c5c197832d02ee10cc8958bb522b2550c5d5929b142110ce141944686b33c4c9908bb50a3a53ac5d5422d88660cec1168b9d05ce2e6c1ac891f05e201449998ba10d3a0ccc9f780f50ea22e7c31c893b1f2a268c9518647204650945d147518c9a189c80e469d88660cec1738b9b06b208b4a838b9d04a658ec44e8b9e886708b45ce82e717360d6419682532c763e8c5cf42e7844a2b7c173869d105e1d42173c43314f208b45ce8e952b1a2e843e5896510ce0b9a3a8ca7915be0b141ac822d173a2ce49518233261e3a9a34ec22d06b2088492782f1086629e416283352a0e2e7448f832f01ea371c34e926116711a76196832f05e20c64a058f0b03c6333c32388ef1f5e1722219ca79058a0d6419e8b39199e42ac50389e3170d0d66191822d2a0e29e459c8329067a2e8c00b86ed204621bc32387d12b1a2b7c8a08f9703ea2e6a173d351174508b61ac833b14f208b42198ba1173618b4173864705a620d21acc22d08662e845cd862d06b20b9c3239273065a2e7c129872921ce213c7188a78886708b45cd82e70c8e195c5cf865f17461b2481186ed06762194873959a86b32b7c1168b9b0c6a0b9c3238a7906b22e8c32f8ba108661f8a32fc6db083b17a43954359845a2e6c17386e90d3a0d6432b8ba0845b0b9c323891f083a1b8c53c822515be0b1432f8ba32b2a455c5d0822d0bca) (q (ReplayFast.packedGroup 6 0x394c06383b528721cf401c8ebb07fa07344104039818e039c07080db1ada039472981d11d62336c01b83b528721cfc3a5874100b23a9c05880af059e38f40ca81c707b635bc04680391b3a3ad4751826d1b7a0fec204927100a23acc30b860f11220d9c43f85aa859f1cfc3a5873d03a23ac40738ea70536038466d805901b635b403c80e51ca6031c167918710423abc0e48dff07b63ad43af81911ade0cac75142cf87f60fdc75987ab1d6907460738ea70536038466d805901b635b401b807901ca394c06381d11d660fec1678eb9076650e439e87d5230e208475781cd038e072475d8e3d1bfe05d607080e502ea03e4054831708ca1224240839506aa376218bc0f901c2039405680a912ba0c5c72e9065042a41c400a84dd1a490b3e0e88eb307f6039c753829b01c2336c02c80db1ada00dc03c80e51ca6031c16784850ea61d2c86f838780aa554c2d3838705c609b468f8dbd08ae1dba242c0e51ca6073475d855722490b3e0728e53059e07340e48ebb08f237fa167c1d11d660fec0738ea70536191c0708cdb01b635b401b8079018e437c0708cdb01ce3a9c05495530b4e01541c3802f16a612ec2f941d181ce3a9c14d80db1ada01e40728e53016202a41af87bd210211940e88caf08fa11cc75d8dff07fa08c4075907128f107463de846501620d7c840904701ce3a9c14d864701b635b403c80e51ca6152c91a8dff090a0fdc75a90412996074426385270b1a38f420b85db059e1794a398dbc890b11941af80a9046203ac24294788a97038466d80e51ca63ae423280e71d4e0a6c02c80db1ada01e406380ad1d7615141fe81cd239614940c88195098e4b5c71e41898d06005cad9818919ba5a346848da107a24a8c01793de8a634a6c489892c8a271c849d1438f8fa244f2059c0b3282253d49458707071e4a1c12992e8889f0bbc785444184a64a1a1a8c6d9067a192ca0540b386a253d4059904b28764a2c9758016816702cca1d4351999e4a2a059d4f506a202ca1c7d2b5251502ce05982251bd90d7610f8227263502ce944835d0dbe13b4059928b064a3c7436f951b00a251821aecfef25150d46a1d84ed2c8d080636f83250be21bfa0f7c6db0df9000e2988c5506ba0d440f78c610c5a000c526820117fa13fc36283371586110416994a706590d4662a8003149a312c0fb820117fa13fc36283370c6643f4396923f06761fe45c080fb072e3082100c35d0006293419b90150a26312c0fb838f0c8208042988c550c661c3487e833b24e60d4462f8253089e1c5c2a54531844a0d72100c20106b90e3e1ae8c610402144c625862f000629340fb901506ba0cdc1c790fd247e152c24c833b17021444605851524e64f4461e85052365144e1ae851304031b0c100451386ba07bc630862f00064054526833722fa407c2898c5f04c618f429887a50b0e02bc6cc91be8a630d740018a4d066e31543c38bf28a270d74112835d03de31843248c550b0221445e3435d800640541ae44f78a1258221aecb2f0006293419b8ac3058a0d7463084f717fa144c3e487af1649144e56181d51ea22e0227bcac3058a000c52683370d8a0f921aecb2f06ba31545618003149a13dc5fe86c514f113de31f86370006293404583372cb2312c5e381f722a21f243e7877d0fd6207cb2983730a250f96318931d256240b21aecac3058a000c5a48a4c80070f94630835d0cfa2cbc16683350006315431686c326010d760018c5513720d741b988a7099b14340948f0886bb0f94630800318aa18b456182d30cf2213480f884f104e14c4516835c8007000ca7e83e518c208945978631066a18ec001872724521c545fe84ed0d8a4c0a1f2c4cd09ee2ff41f289b118790f962fe8b2f066a0cfc62a80030cfa50ac4438c4b0a2a0f9233ec003289117f627b8bfd0a1a17f227bcbc70cfa000c62584f7067e31542fe8b2f066a18d4a22467d8006312c283894b187917f626689b904c618e411186131f2e4fbc49d8c130cfa24a2266c003189626e462f8029099a17f4385822518aa2f1c5428aeb17fa4e6469b87d91842209461e883918592bae12f82232bae36ec8628ec4950b1c440018c4b06660cb40bb8185067630f49898c210fb235445fe47d9884e3f12309c181131a3cfa2fec5fd067e31522fecc5f0bfa3e9c5fe45fd98be18a40019449005226e419f8c550d86216c41581291fe2534a266c0030052190462f88fb17fa000c62584f7280230f428a842707861334407888d07cb33a42fe4003800608941f28b2e8bfb333c5c043e58a16000c3578c610c622b0c2fe8253065a0ccc19d81852b1a30f43e384f3203e125c1f286c521622ff22fec50b00061abc630863115864a1c28580030d5e31844dc833b256a0cbc61e81810bfa1b145fe81291d82371a2fec33515860b4c81740039586315436186330006094c2208b2f066a0b14943902f256a30f2220c25318aa2b0c0f7826318c2317c54782d3192a1ca2001cc550c661b0c56189b9065a0ccc19d8177030a060461e84f3262630848588a8517fa109c24b8b2f044607bc630875718be3e5c31e893b0005104e1e185fc87cb308428e92e083df190439281ef06762bd4b2c8bfd0d8a49cc1978c5f02ee13f43148875100e53e4b2a8c3c83df1c9432081ef136e2ff20f7c1ef0403089462a41ef8cca) (ReplayFast.packedGroup 6 0x51c0ac8048800b001406480cb019a336a002c1b9000a3ae40518dff02c200fc1b981910a82004c66d8eb70ad6394c0e487950f121e2c3a0908927563af4200841b1a6203ac75340a384ea00160028dff0146066c078ce3d037215041da90890e861e346cf8174814700146ff8373032206e42a0801303c606a472982711d660ebc1ed8eb71d6a397c0a38cdb0d16422475d873d0e86413c26f87d50f1a0f540fd82670c12028ca35839b08ca47da002c00508ca11ac75983db1d6e5a5475a40058372064407887db000a3acc138ceb707b63ad49069053080206e400988c1083503c60c881b90a8241f43c680f10f2a38f40d48e52800b0d5c1d7803f0a82418c1cc83952b6e3adc75d85ad01460fec75a855f1d7e394c3c4826d000a3a9c13896911d4509d60a58eb884e70f6c6b6423582b2336a118cd6d0026481a0e8c06902e506e611881d1037203dc7588013240e35b41398eb683733adc0f8823500260a5413a81b9082e11643f6427581ee09d4758429581ee3ac40d782759ada09ce00983db15e2484472f8eb4846b08c407b8eb1024613140ae81611ca6336c139823102c203dc0098235275509ce01d80cf08ca004c037873d0faa3adc8f0955d1d66527c8fd42319d72048c11880f71d62067466d83b504e633840098275023607d45dc8a1503ee394c6df8d0a84eb048c1188eb9061a3f2a139c273024603dc118819d1d623ae466d83b51f9602cc0098c75023608941868093232e504c6b6833d1d5e4c7498788591d4e51c4162827516a22a1a139c0f71d623ae40ce8cdb076a046c1129662846309cc14a82311d6d0a56139801326ce1c8482f8eb684e73aec13993670e420a5214cc15519b50a5620b8eb684e71ba475c80f71d620a541398e52852b05640a28cdb1bfe0ed4234822c84e703dc75880130a8a12bc7598235a3c23ada118c4031e4a080c0f5804481ef048c07b41d182ba394a024c04902e5067600981548337051c66d4175828a394a075c26d04e2002475140cd82b2394a009c0131d6d027623d84731a9100e60a28dfe8027031c07380db01ca03847538d6d1ca6336c03c803700b200e475f801300de44bc06680eb2aa6562c340809d1d664eac1c385a70e9e1d2c2fb8ea310aa0a5475a83f30ea5027601c8ebf01ce3a9c0708cdb01b635b4009912f2aa602742e1819b1d61004e01c8ebf01c2336c0728e5301b635b40738ea7018e004c06680eb1d7208d46de817503323ac475e85c303370fa44a7419988ae0d7caad4175a756115c07bc76f1d7903ae1da83b31d623af404e8eb2819b07340e481d11d7637fc75c83b5076603ac75840138e7a1f5401c8ebf01b635b40728e530026033405181cd0396071c0e48ebb1d5e38f46ff86870ebe3ad41ed8eb102ea03ae91a8eb2819b1cfc3a5873d0ee2038466d80e51ca6036c6b680e71d4e03346de81991ade0d247518eaf0656470471e40cd81ce036c6b680e119b600e475f87430f1a03947298c7501d6555406640eb8d02216420b862f0a8236040cd819d26f103360738ea701b635b40708cdb0e7e1d2c06680eb00261d0402c80e51ca6031c9fc80f71d46460c6b7949f032206540db8e3c81ef00e475f80b10c2a449ca658cb511a63ac43b686431d3903ae01c8ebf06ce1e5c75e40cd9d6a033475980391d7e03ac01780f71df903360098eb90e7a1f543a080391d7e038466d805901b635b403c80e51ca6039c75380ad07e656dcaf69187019a119423385ad1d5e3a8c75d93ed2392182c3428415270903ae75a80130e861e3401c8ebf01c2336c0728e5301b635b40738ea7015a08c407585411b3e360471e8191031e0f6c91b87bd1d6108c6aa9809d07b63ac2075ceb900723afc07080e501d63ae4729817314fa121c2a28eba81d74ce409e822d0ba61c0c53e84a3150d004e01c8ebf01c2336c0728e5301b635b40738ea7018e12640e882351b7a03ac1398eb5002608c2139c0c701ce3a9c06d8d6d01ca394c0708cdb00723afc24c81d1046a36f4075906f0b9a0fa2009c0e51ca600e475f81d1018e039c75380db1ada038466d8499046a1cf402c801301ce3a9c14c8dbd0932038466d80e51ca6036c6b68c7506960b0415f82c30e9a0f6c42c83dd07be43f47588793082a115c5c542358e861e3439f874b0e7a016463a81991a3e582c0fd8d6f04da09cc27c82bf1d460ad482b80131d6907460e681cb03923aec7578dff08f208d2075ceb30e7a1d9401c8ebf01c2336c02c80e51ca6036c6b680e71d4e03ac1f9949f1d6a155c0e8846508f237fc07887451c79074611a83491d5d03ae39e87d50e8201e48c380cd1d5e3a8c0758465046a3aec008c011029637fa075c3952b6e0d543b18eb48073038466d80db1ada00dc06381d100724eac03780391d660fec0758ebb01ce3a9c14d80e119b6016406d8d6d00f2039472980c70e7a0b3c41081c71c7900e601c8eb901d608c675d855708ea4492075c0e71d4e0a6c0708cdb00b2036c6b6803700f2039472980c707fa07343a9874b21be03ac6de82c51a3d03ae0728e53039a036c6b6807901c2336c1fe80e71d4e0a6c01c8eb903a201646ce87411d7a0c5c9d580a900a2052c6ff889908ca11cc23d823120e203ac9138032862f422466d403983a23ac40738ea70536038466d805901b635b401b807901ca)))) (q (q (ReplayFast.packedGroup 6 0x18fc9a987250e2a140ca0f85ab046a389c197950925464c3cb28939080730884b1f858704522b5c702863f0e4a1c5429785532a123a0411a8345031218fc9a985872c7e381429795090072337432387250e2a140ca2e86bf0d8e14b42aa85510aa616bc01782a31d020d140bb85110b4e507c9a3850909da08c438c8887101207f4a47833d099e109c5ab41fd9a6607f45438c8522bd062619682690c7e1c9438a850326a60cbc84b85872c7e08a47028ad7046a062425c823f0a22154c6d5423f892a414c66e86810e3d08d631f87250e2a140c9a990970b0e507c28485ab2122389c0c78d0903ce594424a42318bd612da113c1230f31083e132946a83f70cf4a0941db8426076a0f1c5e90d35076e13594cf1b9507463268ac4839f126c3628de2838f4d1c63341b98af21c5c76341b789c2405a0dac58700da087c1139643079e00ca0d7c4270a7906a67d88cff24e50676869801083371b7ca8541998e424d9a082d68d296903de048829081cf358436f822501ee1c04381870f0be2041440c80e681ef1b7c178814b21e212ec86d80e7843a088c178810f102e358436f82250eea236c73185d501ce03dc0368199085244240118ef683332e3418182cb172103de17890c10dbe08943ba8d61016605840a5831d277a0cec2e2885d01ee105c2d440f7971a22146be830319162812073c6df0bb201b420f8f82819b039c07b83251ac203320a6d5a51a0903365f780cd15e603dc0738325044a2fa410e86df151a2504059814d05060a2c0cc8337143651ac9d38fe3238e41946c7419985a618b4ac0879b0f920934ae5913c82f7191ca054175935200120aacdb71a8601548eb40f7819a2bcc07b82832969054e19b907281ef03dc0a9815517de0334579822517d22a3431686c3169a033457980b30daa0cf488e8c8b17da284c50d41558cbe039a0a9c0f701ce4e840a6cbef151a0b4c07380f70db603345798941029a0894866951b064a08741118321264a058491389471715053654682d301ce03dc1938f190bce1bdc5c58be91e2a05340a98ceb11fa546a0a9c62d076a53520a6c241047e5ae40118f0f076633aa07bca8d01ce2fac07b872117de0b4c3258153169a0c9c0a68f1b013e3c620a9cbeb2b0a0cf4180414d951a039c36f83272bb63a5207bc0e701ee03345798327044a358410040f781ce2d344d4958501e30ca400240eb8c8e3e5a073c0cd15e6039c5f68bf1044a2fa48798e3481cf2fc40668af301ce03ac059814c81d70334579833714363e5c12c927281cf08945f440cd8c6e2a3416280e717e21b040668b4d066a02cca2840e781d62fbc07b863f01e22a3439080cd169a09b436a80a30c8e4cdc34d8d091b42039c6ed94b481ef2a3416280cd169a0cd40598be90d8618d4a2840f1951a0b140668b4d04da17ac2f48beb2b0a4ea4a2140eb816619bc19480c8819b03c406680eb01e318dc5f8833501663892075c335016625949d08be9186a2faa066cbef0166032e19380c9859a0cd413682e118ee0f92051c335058a020e19e940a80b7496417840538abe5572024d0eb0a6900fe2f485128073137c0db802f2ba5004e1c191d521ed001600282f0802301d43f940059d6e00fc7598401000a3af40088dff007e3acc1d2848310fd001601f8eb301ee3ac4002801306ce3ad49038272802303dc75880111d72004c01c83b5053100e609580390092067466d40498022074201cc1b90072012475d403980a638f40088eb9233a41f43a18235000a00e2029c05b00223ae40298ebb08d2075c0418eb7000a076c0ac8cdb0372131c01f8eb30a82004c20081530526014492b90511ada01e484480c90e7a4d0c2928eb507fa0d9cad88ebe8107004409580130105014e09580110026014c041c15502e5014e0dc80498abe3ada01fc0f71d62001400992071ada253c0098005240e35b475b838d00223ae40dc8541009237fc235803f293e157c72980532c4a38f2029d1351b3d01260088eb901ee3ac41d78005028e336c844873d0faa418c75d875f01e100fe0098005240e35b475b80111d7203dc75883af08d647ec3ef87472112470c66d4039a11208c2008c011007e00e46b6894f0372004425c906e807f066475840398026001490340119d6e06e400880cb1d6100460dc856b1ca6155c75d816119b6033c75983b1007601bc008873c800b3adc01c8eb1000a35b40da8e53035e38f40e381b90a1606442a08013007e336c01d80cf03f61e2c3a0806f1d7a4eac8ee9334807f00146b6804b0372004c01f8401012e199420d403f9d6600e475881611d7200146b681b51ca606bc71e81c7009606440dc8013012e1994145854100263a9c06981fb0f16444c8318ebb0806106a01cc0051ada06d472981af1c7a071c02581910372004c75b80a30072434c66d40398a82033c0fd878d2ace1704142828f1d4e3a8ca4f90d0800b3adc0248e3d0072394c01f8cdb000a3ac402981b901063ae4065c4571f760e0c2d18ebc8107020c06481910a82004c0518eb30766422439f87430e961e340fd95b503963aec7578403041e373c7518d6f1d4d028e3de840119a2355419f841a809300e404481b90a1644b201cc0051d6206440dc81a91c7a00e40e78eb70abe15ac75d8eb9233a1d9c3b9817b098e132c8208eb4807f0014758801302c2) (q (ReplayFast.packedGroup 6 0x1c9433793c91fb60424917869f1cce027c1328fb51e523b24741807f04960a5c0e6896b0f72366c136934684cb399c917803b1da63cd47e88e8b04960a5c03f81cd21bd042607485e500021a0c477935d021225547694109818e3a2c00a8fdb039a031c745823500b215041229201000223bc6bd801504b2266c0638337057a15cc24c939d021109669178fda848b000431f8725229a449c11fc0c30162240a11ac047000208d41ea8d1c846b011c68e80470463346c11880c7008e005407485a71a1e1c942b98575082a142c93f83db192508c631f8fba83fb36347b883db1ec5062652783c3146d03a6000863f01d212fc0c486b90b5653dc848822526a63b2a0c4c63f031203a425f92d50d7d0626074863f0b0a000439282252ca21c5447f906681d308a431f8725002a031c2ba850901d216ac0008225123e0e12074c0c7008e1c9400a85750a1618fc7f980950d7216242c586fd0b0a07642d0855d01d24274173857d000215cc1b7824526c6000c5438baf17960f0c76f8647247a4f546938467126903a69fc81730066425c0c488a0808f03a431f872500ea011c351841520b5062672489891cf103a6000863f0bca442403a8ef881c7038c05b853e80433a4c1a48fa4802b089400a863f0e4a00842f580e92146524c2ab86a281d300842f5801521b6000431f87252926038c9e5869a804300040c494c5002a03a428880c70c7e1c94a49833f234233040fe85e52576000c3688021046207b40f593cb0d3e155c2a98cbb046a321c7ec4235869231cc8c04231a3f245fc34f41fd802a524c31f8725209a1a8a0c4c0e92a99038e93a917f1b91005600090db002a0624297852d01c618fc39291670b3e23bc0fe94b4831314b400090db002a1c94071863f0bae1a7a00ac6e128e216142f2863f03124e1ca6f8014831301542c2838529ee23e2074c0e90c8e18fc3928ec30d363cbc34f40e98c8e18fc39280e9047e1a640c485e526b9062607482590c8e062411a82310e4a18fc11f86990bca000c13293291d3d099600285b11ee5096632387250c7e08fc34c85e5257608c40748189046a000c00085111d0a00841c993970a12154467e849d1ee908c632380e9031208d4392863f047e1a642f280011d0a096495d82310aa24e5a118c2311d090966392863f0d3201d425c85e504b247cc11842598e4a031c25c857b064653640b6423f81d2154c34742358bd64cdc881868e846301d44cf4189844a00046d080171a1206242cf81fd9c0a14fa0c4c7250002005c0c48d090c7e1a642ab917f245a46520c4c63f0bca161492a814fa6121a62074c6470c7e1c9434f80e38aa61aba010c0211849031e31f87250d5e159c2b2855504121a7c00088ef044a487c19640398da2502a010c5830da23b74314864d10750006114872500024114405905b004218fc38a850324ea4adc10440018072031c2f58001044a18fc9a987250a362804b1f85872196598c07186812b6600841d5934726be06248a188650f5e21bc3e881fd15ce0b9c431901f0b4e0884074823105a2194c3699025228e1fdc66e845b29ce2b74212844507c624bc191814e8463455c32885b115920c8c78741fd84a618dc16282788313000c5768a1501160b146c18d890b6235aa071c0c70bd60004112863f26a6280411080c70b4e1c9401c863f0d3e191c2f5851b004200041739353044a598c9a3858721960eacb1f80e32286218c80f80e9031249e41874189a286219c360814d8a0218dc39640e9aa4a52fc2888ae11876315a071caed142a022c1628c6722bd000639280390c7e038c29185630d3e031c01085650aa2142c28d858721960eacb1f85410b4e34ac112934701d20eb4000861527dd00069a388e1039a18fc2c394750f4e187c917800105de16a2000ccf1052e0174b0988e105e2055c3b080010656560c6f38d12800300046af91ca81c71c941f380c700721c9428d80210b0e432c31f850b0a06038cad98cdd239a38340a685870bd600e4392851b0042432cb1f905d029f1b9ca6b414da6be17ac19790970d7e1b9c191831881c7140c06380390e4a00842c390cb2c7e1a046e8814e818f00e4392851b0042148c28480c70c7e161c96a86bf06460ca437340c7807218fc2c385ab0a461424a7b92d50a06498c39286a30ac6142c20a851b21960084adc80c7212e0cac35f86e705aa0c62063c7250c7e00e435184150a46158c2a985670d3658fc1d680c7284255f2063c725007218fc2c385ab0a461a8c20a8563219656e428483850a3600843739064807300e402fc01b003e4bf201cc72501c6161c341880b2b66008401c906f0bd6179431f846f0d2a4d4c6cc85f90cde58f413187151b420b7c684850329ae031c29f88d127d60f44373802f0646063c178800500be16a40a582e70a922f4ca57892f054a01e441087590e7a2054844814d0ca9038e01c863f0b0e16ac39289b728dd00e62c3863f1b320084b1f872519ba196434186890b56015401c80c501c60f9c28185090a7e4244911907f065e54241858f82807318fc2c3861f0506366487a4021844258fc2c3822915ae38140c4803903fa0cbc19982b3004107f60c480390c7e1c9438a850326a6425c25c849520a63374340820880434a8c2b78cff1bc212e424a85730d0200820c4c2212c7e161c1148ad71c0a) (ReplayFast.packedGroup 6 0x215c5e0421b819605e45e08433110a2e340658b3f067a216453f8e951776086c57284fd2639086e59f833d0daa110c7f78bbd174e54341e188871d9e202412993d924b9032e10d901b043621645d88259064a091c0658a7f05e22b941698101199e283419b94150f921df46eb8177065e4b2c456833b177a31dc8aa421b90b22f04364821b04b2092453f82390eb9099680d8bc084b313e45d84247976207dc6ab421b90b21b2412382490472086c8a342498d921bb4431901f0d820cec8118e910716191c5dd8bbd263a56b4572424790b21b24376886f0fa2218c80f870b231e091c19d90231d220e2c3238bbb177a3d9c1a64247a53613cc5d3421b866a0cdc5728a0d24e6086c5de9023048a192442c423990b235dc312824684371b24376833b124e4a6c124832d174e45a45c68239045a12c49e890431f6e0d9410d8e028493142c364833b0e2e09243848335068e2b94697866310b1092694d8ba7065a094c28586c90dda21ac39b886521ce092457290ef10b21c941f386c90dda21948739315177a451c264860084930cb4129929b174e49cc81a8bbc848b1904990824517624d4c3209659171a408c32386c90dda21bc3e88865141a0cdc7ea834d057a47349fe90ce848b14443648f1328da08b46718a0d03ee0cdc8a5423faa662de211ac2e921b908c62f28a2083fb18a49bf41ef8db2192c19e939a83af1bb4432886b0f5e1cdc0e9c849053e43ba0b2c16527ee07720e8c2db15bd072e136916b04da0cd45c49204836724cc42c414d867205320cbc6c528a1065667586fb19e504b6169867882130c943f2881904920bd2074c7210bd218e432b908b136a1a6a06ac64b29790346a428d5c818f112451540998002106a037c5811ebd011e2f381ee806f18bc28083370ce5005621792d4800318fc9528015000218fc11290db002e247c8c540218bd60cfa00ad65b01d217942f5800100063eac19f8015149e28545118a3703120ddc1b088410fe200da00ac0e90bd60cfcb2d8fab0bca000c0008021071a011c00a80c70c7e1c9403780d118822f2c600839306ee1b1461280d51c46089404c9285299a0e4424c83b3092a425c64740d581d217ac00082252989034631480d117ce2a5457c8b5681a318a47d580d1100a0ddc1e18a8705622d1a068c0d501a201645b740d18c5219342c183c301a10356314864d0b06123c55680d186c250cc0688841032e4a9a037c0e90bd61794010965b002a000403740d18786533498b836080df000c1c6806f17960e4c6028c2480df0cdc7d58003071a01bc6028c3e80df18a432685830da21b149b792b126e10166326895b0077572488540378c524fd2010c0c7002a03a401080370d2a15cc2f284b9047e0eaa01bc03701d2179402380c70c7e1c9434f95fd2442167c21b8fbb00760bbcb38816c807759c40b9403781d200540638681027a12e42b9402181d20054000802107e2449c037868104b1008607485eb0bca00dc0018047002a031c00080210d061a040688573007601fc752848f0b4e33c404f8d2b0b521e9c0e9815702c6092c14b8233197a57e4654403b81d2008434187250c7e00048a686811fa1008607485e5002a031c000863f0e4a00842bb869f26ba00ec0848ed300b2074c7ed405981aa016474540d591de255202cc0cf00b215047e883d7224e23bc900802f018236946bc80d52396065472841098042011c68e403b800203a42f580371d4a008402380150076169c695403b818e03a401085e5000217ac01b8fdf002a15cc25c80030bd63b7428e81d6804303a42f585e5006e000cb2d8047002a031c000854107aa1a5406881b300b200847998f391cca3cf403f8ea5091e074c01d935f1d5208cc15285a71e1e445492081570ed2058c704812d1b9900ee03f8f3d1e7201647d58eff1de6266c2fd8191188230042658377076e58540848e40804306cc06380e900020f5401b85e50bd600540108e891d1e3a4c247824b1cae435c38b8e7c804306cc00083d5006e03a42f285eb002a00847e9848f049600ec76b40218366031c074800107aa596c2f580370bca000c00a81d300423f5c0e58ed1049607420e5c34921ae3e6a010c0590006150403f8ea5091e092c010829b0c9a266c6208c0106ee072a010cedb21ae00820ebc64d1881072e0c884cb0a3a3b7425c8495212e169c72541b3808e00041ea823082133b7484b8499092903460688cd501a633ba01bc0e9002a031c11a824502121a0434a806f006e034606880cf1cc901be03783f507fa3f5a037cfd307ee3f9a01bc10901d21a542f28015018e00dc0fe8e8f1dae3ce401dd0d706923e8201bc725048a04240d982350a82031c00a80e90b4e1a0434a80370076000403781d31d1e072c0e48f771f4238ac1848016836701e403f807b1b46393c2ee96070366476a037c5df00de0a9479e41d3818e18fc0e681d303ae38e46fd9353212d01be02c88210bbe1cf40378f0f2482058c0ab80171b9a382417995f883fb1504063801501d2169c11a824502121a0434a80370bca17ac13289a9067e177419181fc84cb01647688e571d523b6c03f81cd0536266c0c885dd07b635c201bc0591f6a3ee47948e831f7a01fc1fa81cd0536266c0c885dd0692366c7c98f63006e1ddc2ef8ec88213091411a805901d2169c00a80c70c7e))) (q (ReplayFast.packedGroup 6 0x59043838e34862700a4175430f903a2eba184c2d314890c1663b903c860704c41698858860358ec47742fba15e401217cc2cd14b90bd617881610b51052671b8f89029237d2174c6db11850b9e9c484cc85bf49b4400889c85b70cd431a87af2cce5602074d3a101d10b563199404859f0b4c14542c385a64e32020c1850081039e19280e685731b243c38056856b12ac92840418082234a0dec0db0bd622cc26086d30a3217ac31f84990e4202cc95687f7037a505c1b9822520aa076c9ce8d4a837b1264534833d2b0d036e06d8ab5056a276442c81bd0202048c54984a709f648541bb90b8837b06f485e8ac6856b06f48608ac682830c140a041cb865a0cbc178821326be06340288fe8837b036c55a81bd153e1464251914326422194436833b1012207caa189d925360cbc9fd8aaa837b06f45398ccf037a29cc06d8ab513b20cdc9f441bd81b62ad40de84ad026106f619e80db156a1bc4441886f0a2214543e88aab21f6338c4ec40db91b2036c0d989d9037a2b1c36081f5157a0894110822914c6116c54981cb129106f60d98a7301b6276419e81bd09862aac27a8749153e4c4c0bb832f0652342ca8493e5238632fa07ecccf01f90ac62799382836b58fc0da40a38daa028a153c4fd08950a96b2f9436850714041414275866a09d2151cccf054d014e0728052853313c490e42438a1a16ca0b1c2430165013e02782fa8177058c05d42978e4a594214ac4ab29510a4e21b849281fb142c07e4043999e010a147d39525210a2e3178678850718dcb2942758c624a0a139c7251e3d09ae2c686068407015441841ef80aa224a0dec0db13b21cc454984ff0d8a06cc5398337037a2b1c0fa8abd044a298c0e5916b28a106f606d89d90e622a4c27f86c50a060cdc39184c306524bd4380926d0c46169436d872d157a4f4c56041b38366406c563914310ca1fdc1dd8a9f01b627643988323152619d417841b381b6406c563914313b22aac27a88d906460bc412b94d104262a7c1ba92dc81b7036c89c41518e4633440a140db999e29cc285833d040a054408d8329248e2b1c36081b3216e14440de88650de212642b980db252a284c04b41bd823606f4509818514c62aac19a916b20f506ce8528ac682a3333c00b8329158d050e261901b188a15d46b29045008a006c0f58142826304c40a89138826306cc09881ef0c66032a0f7c26b044a17ac52a863110b10546194826a826309ac194827314ee272c0f781b30c4609ac09882f502a104c64e581ef026209ac8d8908682a308b4098826b14fa45dc51e943d05f21ffc1018f8714ce0cec0a8929e84e7215c13541ef84d607dc53e832924d906ce4e5826b03661c840f7827314fa13ec13a90cd14ce263c91f8a3d0d8608b49bd80ca84eb272c53e84fb066e09ac24c8275045a28f490c8bdd0d86299c4b280ca84eb12ec135427384d609cc32f8a8084e700040658337260907be19b826b03ee29f400084c30196428c9828a808367272c1358859036607dc53e901b0652299c936889d0d761ae436d80df150208940f78a548367272c19b81b3044a032c3618273150614049574273866e09ac31e95a121fa443c53e84ed25e909c61298848836729544e5808b03660b840e3894884d72a1c1358a830c5209c41ce89ca84e309ac5418629150e450c432882728ae032c112833f03660f0442c426b84e209ac06590f9150d09c6543826b019618cc9e18a810b1a295419a82711e6e1b8c27e84f30d7e29dc2178a7a84e3032c0bc8a0703e909ae543822514aa1b2450081d7067e2162132c22501950966251822c848b1c3c35b41558c7e51c415c837f02a9086e41f8cac83c71c4407cc9b32075032e0f18b3f01f22b9419a8271043622145c680cb196221144329143178209143908bb1039e1f94116424583c62cfc138821b110a03e4572833519622114432914304c9078e138824504b209ac31181e284e3086c27e8b8c84b30cf407c8ae50436221412c426b867a086c4428b8d01f22b9450684ff1962096624b8a7e848b03e457291bb14fd086e1228b3f067a1b5407c8ae5066a032c658826b141a463c045821b17821c841388bb104b22f744348519045909c66588509097a3f6497d832918d109ae07c8cb1048a2cfc19e86d515ca0cd4065850d08662f0436080170c72148c0f18bb109f2448a122c0cb04362f0439083128437450c43386c90d8203e45728335019632c40a691472afe283427c8ba71762230447641e381964d4c10d8bb081f3091459f80cb0c82249c19e81e31782005c09a826304d62ec4789822d22f64b2c9f780af0186196c0e88f95236e013435e86b90b2636c42a680f91f7d09ae0658017048f199412341e3848a032c12480cb0e42091459f833d0c822ef40f18a0d2baa48a44bb8ba7171a2ec41e1952d227e3f220f1d0cf177a032cb2384ed0e42091459f833d0daa190419b825917625964b2a8885174e4dbc81e900f0c8e0af40f18bba84b30cf49608bdd110a1414a3642499426091e93991a322f5091612380cb17820924ad0824484932ef40658bc1048a0cec8678249066e355a124c6c90dda219c43286c12c8a55fc506929b174d091e0658239864a358210dc519045a1444671946c8197032c59f833d10b2086c5068239171a221427f862f191629fa11cc0cb02f2) (q (ReplayFast.packedGroup 6 0xedc4e182cd249a4a6a1dbd0c107360ed43d68839000226ac97688c1137d0ed6860820111ea0e6c03c807d04ea270c00089ab276a2372100c39b218201ec03c807d0402061497589bf076a356c6af86651386369c3248d62876b430410092eb137e0ed441f888b073601dc048808f124a1444294852b19d2031448a825d28d50806860820113050ed6860839b00fe01f497689ab00024af44e14201876a20343f790c109e60e6c03f80790cca270c31783ed06e60b9c112820112ad0ed61cd90c100f601fc92e895702220ebe26a896c874b141c0c292e90446184c12f8e9706ca50d49ed932687470cd403c807d07450e6e860839b199e24521cdd0c11332237419e839b13060e9447a91bb0a221464671896c874b430419e839b13060bcc7f743a38c62544a1cec33d073701ec03f8d17227e54b21ccc33d12010e5603c807d04ea26f21c9c6030d4e1c321c8d1b912cd0e1e49081c0870b01ec03f8d1684d709ac0364339a3323c1a155d2ed10861edc31382aa856b4bb441e882928ad0aae03c807d067209fa10ac8bb09fe01fc03c941f0afa161c4d5837d1dd1083e32487e284030df44d541e58a0e141445241b380fe01e403e8de925664af20bec2251355057e3148633137e06d44d5414d900643c2077c0ef00060c94a8d942501de000c0a6815f0dbe0874a8d8325249e0c7c0a585f10e05057e0a680ef0006546c02886df064a0b84115919b1122474c107908f042a0c6c8f78b27067643049e2901b087e02cc100870f13ae0c1452f92af0555053607780032a36014436f832521b60894110814105c2493c18f831b03d203cc0a3814b263639746968d39085214d417283031e2d03be667914310de1f44436881f10d61cdc432814d278a1b0486d80ef02fa000451d88450c6e4cf48e28b1b0b0e07dc702815f06a505f60be8e250a0227ac8068a4a82fb18dc3178b2c82bf05f41628b0502be2c6a0beca9b1562057e2519184829b333c112914302be219441390db1efa453c3d483cb182e515c60e40efa28603bc43787d110ca333c1e58b05153628a40be8c1681df450c0af80ef03ca095c7a88f7a81df057c232914310de1f444338865029a0ad431980ef094a2b9c19a942b070e333c4ea40efa286219436480ef066a0714a158387118206cc4ea92b50dad03be077938f15ee26c44f542f9866a0a0215ac259269a0ad20a6c6c115722c8cac6814d06764a6c52042b5904e09f49e28e2513aa515c595817d1491079643787d110ca1ebc5888aa718660b1419a958d0c6a359a0afd14310ca1b0486d821d0446333c0af8a41268a079419b964518a2389413192cb0a9a18bc629415fa2861194432882721f209640af41e598664d1412b415f8c66515c2ce837306fa4e3c5fd82e71491042e2cb81f5002e057c0f28633038a07d40858ad115c61b3c1bc86ed06b621ac58d873707462c7c33c82d305f1042e0e2815f02162b246a786c90569042e367810b056b14440fa8c2b09f218cc2868379095a1bb4432886d0fd6207c1f79557011207c4a6041e5856a45bcaf291d51cb6098c31e92732596079430e42b58d7a10bc157c4312771057e0af80cd06fa02cc00b81c50b2e18cc91282b515c605e409a8bb282bf20b40af8017038a165c0bc8add2b4604d45c7415f8c6612b41bc815f0de1071615781c505b73d440fa41c5855e42d413682af0d9218d42cb8acd05c64f0c16d86ed206621942be8827038a333c29a86e9105e17dc20b94bb05ca3fea16dc635278609b41d1800905ca178419642af816618d4157417d85b64542083c1070c6605f41c2833922410e160be8107070a27441c3c335058a450c1408864870b18cc27c82af866a3cda0bec10703ea18cc0be89e70d9213e441691471ea22782083c2af13d22c6434b810701950abe31b945f22c63892117c63b0c86492a043c085010e02d405b91fe82233edc9c381eb06fe0abc088963f045d0abe0f58fb706fe4e1c157952683d7048c25a845f085a07ac1c280c10276125458e849083d74bbc22f938721060e140f581e121910e169778f51216a117caf28be286ef28545a38bdd17710dbe77d886884c300c431e859504c20d5a1b2d61f00650d862f689ec86af186c8b6861e86ab276c0fb8ab68697276c9608ab6868f10e42e89494864f16249154321886a405a189c5a7264902862c680a10c2a178a16ac45521da290a153c49d26810a861be9265054d0966189811d85aa1b3424f82590d82005c66786ed10ca04745fa910714390476ac982d5093e005c667811d143e0cdc31982a085ab0c841938bd722860b544324327ab260c8600b8ccf04b21b0460c8a2722860cdcb22886484b30c8412c84ab045909661908259062e00045ff811d142e389419c822515dd0c8618b800117fe096408e82a1044a25c212cc259062d087e06584ad043d0c5e18986e91f950c4e091914f002d047623f811c84b3126407e411d823a096428084f31449096608e84a51261047624c86e9023a1ce449c411d8e0e38d408e825926ea41b4161800117b1047608e82eb0166096624c8738823b02cc24c95d10239087ea3d80ca823b0bac10f80b309da126489590b3023a108c2318313095a0962189c6c906e64cb405984990d824c8c38590391851087e1758313016612640b1831702de087ca4d90b2862f) (ReplayFast.packedGroup 6 0x6a433782cd04ea0b843d987cd069a0cec1928e3f063a0c6c0e59096835305f419b815f040201e403e81a901b60b1413b87b50f06406ca7241a982be1b7c0be833700f201f41928965274209ec0d486350afe54542cd41a980f201f446782c504ee1ec43d9879d0f9a0934ae5834c82fb08040be81a9113505f60da8201112a011c44b82c502fa2294362815f00fe01e403e8325042a22dc17083a31afe3c4477780b319864bd210ac201112a011c44b815f00f225949d088b103cb09ec2bf8452836b08040be88a50d8a011c44b815f09da0e8c45b81a90472226a0d4c201008e225c44a82c5066a01e403e81d50f921ebc13b417d90ae057a023c1e502fa057c03d807f0352011c4b784f5036a033410a877f0ef61f0c40384d509a2134c652895f0a221ab435a86dd09663d44248890502564b6210ac15f03ca011c0d4807b00f20cdc0be896f09ea15b20dac96f09ea06d2023c225008d06d619b807b00fe01e410a925c808f011c0d4817d055625cc0be833702be1c8c0308509036a24f2155c04702be1c8c0d4807b00fe01e427a833705560184284894510464972155c33709ea01fc03c86c30c6606d443d87f107da01841bc8509123508564088785034a040485e815e808f057c39181a902fa01ec03f807d008e2104407836f042a0aac27a83370c5232da155c17d00fe01f44b983370a0236ca10ac17d0352011c42087f100020aac10a897e85570004321817d0352057c39180471082203c1b7883900f601fc27a925d09a61aa44db8951066e189443a404782be1c8c0be807b00fe01f4155836f257a1814157827b0002011c4bf84bd24ba25421b7c07b00fe25ec27a925d09aa13444a68fc112cd0abe03d807f00fa4af4976860527fe25cc13d925d0db617a484d89448557057c03f807d101e089415592bd0c0a4ffc32f827a855705f44bd89a1066e13d415541a983ca080403f807d115e0dbc406883f035222d495e92ed116e000445841a984020794457836f101a20fc40782af03510dbe0af872302fa0804455807b00fe497426a88a5115214241b741a98402226c31e817d111a442c1318647035107960be820100f601fc0f288ab1a2e0e74406889b107e0abe0be815f0402089419288b1280e4bb445a41e5866e13ec0be815f040201ec03f807d24d207dc3bd8783100e1f3c68b81e5044a0c944b994071b6625ea0f2c399069d06d603f80790c660df48d487ef26d105f6157817d02be0e1419b84fb24d21dec3c2901f03ca0e6c1c981b5134d0e6e3618f0087271c846f9813504f61b44131863d259649cc26c833b272618720f2c2af03ca0e121c8c6c31c990e16157817d040201fc03c8385116e37a43f4901f24e60cec0af8201226e3a44454827b0dba10d4b4f4385840205f40da88b1055e01fc09a827b174a227a157c17d0c7a057c10081b50366262c31988af066e1404361807b00fe01e442d870d0fde1e141f681a506e60df40808799019906ce391965482fb09b40af820102fa06cc15788b513260cdc280862f0a064bd4655901b0d8623541c2890c855f080403f807d0c4a4af4324884121ce1fc442782151c62225210ac07f00f2140494741b3836622d40f2d26924b634520bec15f040205f445a89bd066e140439096470a0614144c9894d24d21b143c2877d0e1a18cc4d085eb0722126c956417d82fa057c0f2820100fe01f410a964709da140c45783371b6608944c5421580fe01f445b8995066e14042818db31df6269a0f2c7210e4626520bec20109f2057c03f807d02fa18a410a88a9116e1464b23943103ca09ec24d92ad0fee37ac07d837328e222c210ac07f00fa0cdc93487810f0a20fc1c9417d8c5210d40af86dd00fe01f40be86030afa1afa0bec4f900fe01e442087f107d5057e10088bb0a020abc10a89c3040222ec19b807b00f201f40af88f50c6209d43da87b30f060694934810113324ec48f5895682bf0abc0be815f073505f6361817c8737080445d833724ee08544e1820111760cdc03d8079034a04048a788dd122a0e161699450855f08544e1820111760cdc03d807f00fa260c27a838511ea0abc4df8625196d0e1603c807d04ea0edc40387ac855f080445d807b00f2260c27a8337070a49a44cc81a502020e6c4ab95470d7a0aba1cdc201117601ec27a8337042a270c03f86c524ba201c8be4385840222ec27a8215138601ec03f807900fa1e043bd87b3100e09d492e84d311ea255c215838512da04444cc4215840222ec10a899924d21dec403839b070a260a1cdc201117608544cc92690f0220fc3c284fb066e01fc03e839b13560ebc4df862907250ebe3c087b3040222ec19b807900fa06d4b3688f48737080445d8215133249a43c184fb066e0aae361863310f5085610088bb000226ac10a89830a060e6c4df82ab0cc623d21cdc639042a4a944c14215800226ac392820111760cdc03d8079098e13d41cd880d10221ecc41f878525da06940d189bf020207c41d7895711ba08549da88f4875f1424af384bf09ee551c81890410aea33346af439b840222ec27a807b00fe497426884d312ae1444215887712d90806860807f00f60ed43d688070402260c1d790c10402260c1da87ad100e01fc03d925d12ae42c41cd43b780f601fc1d186a909a508061da87b30f9a430410088f5066a))))) (q (q (q (ReplayFast.packedGroup 6 0x5849de8c5d04ef17cc00085f484eb1b7c8d2831e82934424011830d224a470c01582f1028e05840918e1f1efd04ae7b694ad1ef1024e13a8323012604ac01580552532453c0808123029647d436f86e30be6052213ac093064646940498323025600ac13a926b20ca1b7c178810102962d740a4cf791a060ecc0a442758dc64194935409981321062049c2750dc60c8c0498277249e0c6213bc2750dbe1b8c1918b5d01de1b9435d802b062a4624070834306820c8c85590db00563e0c33584051c3637f491892df02e5024e018809284eb0c8c18f90db20ca08444b1402b8056436c1af896306be024e016801d21b60c8c8558dc7071100ae049836b06d20d9c00f802f005600c41918ccf244e39ac2ea86df25764ce4afe82f11f0609d42f9822519ba169466b8c232221024e1918092830f2b5c2c2822a8127232c049903f24420d1c86d82f11bb2014435e84831c42084418f40939f06024c13b81870b7a172c6ae848323d242ac1788145029615cc4ba418784ee061c2f9427791961c849d090cd075211f4239887281273e0c04985f1030f0ea41d380b70281024e13b8f83119616f42e593bd21b6120c3bc906f2182061c05882f10126363a13bcf83119617d42fb85850b9655cc93e42758dbe171c2fa424d96f22d8c2508b4680b7163c02d4215a5460412100c3ab2bfa4ce470a80c301621a420f2c3010659072e36186c5169d071610880511d3105468e184c319a20374884891d02a106a6a68821315ad03ee3fe80fa83470b34a88419f844636ea0bec58707d22aec1cf933882e308cc076c32902e9038688480e11f05023601381c901da55843aa87670e960afc046415f850e22420abce0102ae3baa03fc401013a226203ec181228901ee8fe80012a7101e65288649149d01de95a940a808312640204073866a30d202bc95b106620dc873888b298d011e1be957b109e0b3a013c047252e05f403b8057004e01cc431901f0f5e1df403c81a911d249a444b407982e2011c4d8815f001242d4196833b216e05bc0e291a711d101de03c80270f5e01da03cc057004e1fac3d7807f00f201f413a8de911d1015e013807310121ebc0b8807b00fe01e403e85090a46015c4d890b100ee09d447384d511c901de03c807d11e6565c06d405782e21424291807900fa015c03b884b11e655dc06d407780ee01e403e827511d60884114845a80af0b6c023402780e608740b892cb044a098c31e8809004e00bc0c6819f03d6068c023817100ee088c10e8dbb0d7e163413d86cb0afa015a0d1c22500f601fc4b084d512e5067e0b886b906ad009e0cf82f102e2098c9f7822324e601dc6d889910576009a0cfc17100ee04a43d4812080e7218c80f819f0396068c3d781a911d601fc03d880924ba1ebc0d488e70efa01cc44b92691ec223a4317800111e501ce0b8807700e5068e03f807b1012072c92e8171008e01dc112821d044625cc364826324e64b2c19d854d0346269a0e5c7af128a06a411288e2835301e403e83352cd9067e02387eb035218cc43787d102e201dc0cf81cb1c4a14044528d19030a36bc19982691241072e0b88335066e238c97588a4833f011c3198863203e219c0b886c1127a55fc19a82b911c505c60cf81e502fa21943f58171035225320b8c19f03ca18cc023801700fe01e441387eb02e20dcc1ad859907da09ec2be84f30dc644344bd4171901208040b881ca8403079403d807f084610bc4bd84f309a5072e0cf81e50c66011c03f8079038a264c478882d09f2072c4a686f110ca1df43f5926907da22d41b982e683cb0ad40cf41cb808e005c2548f511299067e0238017033e01ec8a1886510121df44d0807700fe072c4de863f0002264c68b926912f622d4010818525363b54a0c8e4906160d720e5c1cb04f6011c0cf86c90c9618bc69782d311a9072e023819f1342450c43287af03ca0e5411288f0833f011c0cf92c31079067e0cf8047002e072c13d86e30d8201ec03f807d040207948a1862910ca180c404857d0d62409c4b9910d128a3d8427e88b1108a0cd429888ea83cb011c00b86e300fe01e403e85850bca49540f2944d1e0636b4142927083cb011c00b807703c908060238017039609ec03b807b00fe01f44d386292286180c43286b11012409c4bf81e58a6e53ca0e5c07f00fa18120dac625108906a603f80790c664b9a039c0731a32371a0d1c71b1d22191cb13827a833f011c03f807d1bbe450a0bed143008d057e02386e9067d011e0be804702be0cdc0cf88bd0652068c46f901b11d249a40fb87830f9e50546b088f28347011c0cf815f065205f403d833d034607c40fb88e919a2054447284ed0a064c4c47341a382fa0cdc0af807b00f2072c92f419f82fa0cdc023807900fa06d40cf81f103ee23340d187810f6609d406d800126b209fa0d1c15f02fa0cdc03d80790346231427f856c8347057c284832902a1067e0da817d066e057c03d8079035249a40d1819f119a13d427f8101119226bc46241a98f061f3c0da81a9117e497c0be41cb8f9242f43be8101033d06d60be82c5066e01e403e82770f6a1e0c93481a902be06d419481cb0f661f340ea41cb80f224144888001007e079448341b5858a057c19480470cde0b841008079268e35fa0d4c17d066e011c0af820100ee01ec03c807d0dbe) (q (ReplayFast.packedGroup 6 0x1d416280a30072280c5bc833b03ee0cbc8a881770f921df47a640bf8c7e02fc006863f0e2a00040f181db029902fe05f93cb021101d611c85eb0e4246e403a863f044a055408b88ff02120aa4684814da61a0cb208bc5eb0e4201d411285872cd64c241948f8280eb17ac31f87210d36191c00090d92372350485e872b10ae0ca408086b901661c142d5819d09320dccaaa811700ea11343fa901f2215052691c828e82670d54001823f046607dc50140fd8c6603bc07e8133183e19043618b5f067a053460e801700061c840c7888710120524608814f258228a4aea8c0911f60ac45ea418f829a005c0018b5f19d214440a7818f18d628a20c7c133183e03f43208b5f19d2053c9528c09029a3074361833709ea216c415865d0cf62f520a7cb5f067a03f40998c1f0c821b0c608810b05ca4b0400195d51451053607e81330492307a0a4c0fd0cca19745148f6117a904ce54d80fd0c5a04cc0778b5f067a44f419b8a29142625a460e413991161cdc7184133953618b407e87cb0f9a1f444338737228638c40018649183a18f40998391066e28a40778a12826713b497a8857016503f6582833501fa305c09c8c1f059a04cc0a0c2810f9104e609c8b0504722a6c5af81d50f922c1416280fd05f2305a09cc00302922c1207ecb05066a04e40008c1f059a18c40a082e120362d7c261832910ae03f463b8bd5145213fca2841418282000a09ccb050272000c0a4c6c9046e04ce54d81d5026505063648a9b0586075c60e4139960a04e4514833515360b146678b5f028218fca0695d505c905065828a9b183e0b8419482c518ee18c4608833526f904e654d8c1103ee45443e4885717aa1b14440413381de2d7a097c3290fa504ae2c288350bb503c611980f0823b4d4c0fa4117800219bc53581bd14dd04260a7869a80eb0004066866f037a2a22008c63f000201d49d7801081e716a4073cfbb0851038e13191e500da4eb4a5c4027895a0332005c02700150346013942c8153009c653409f804e4f7204cc0270ea9024e013875a805736d401440238646577c0159253001a00ac10890db01261b8c2df86bf1d3236ecab78023001a00ac04f821121b61b8c2df86bf1b763a640498099238e02a419d80e305e2040406880cb044a333c66b40d1845a03441878bcb0da61cea071c00d284e33742fb40d1845a1b3408e94a31722447c5d540a98dc600ac006821121b616fc74c86e305e20f141978ccf0b91024e0158099001a024c11285f3043a088c2df90db1cd5024e178802b21b60e5c0288211030e435a015c30d199e003404c80a904ee1b8c86d93bd0b5a024c01182f11ea2047c0878147028a080c2ea802b0442000446d8e6305c20c0c7888ceb1e1e3c349a383f312fa4912015c00d0bee0b8c842802b02661c52054c2f1199e008c0499663020208b404c800d024613141018fcb01663da436990ff1b220f8c9b089191ff1024e04c800d004604c4178822500a2032c2f985f7043a1b8c9de831b01e6436c0f480331fd2175440b9227284e4efc0cf85e3028e052c66786830d0247e417b958b04120c5c04940998132089486d81090dbe0264178805101520c6c86d821d063e03cc0f48005044a00340118131028e34e466794250be23fa429a8b970b92340496588ad121102a680d86df0132436c10e800d249e16fc35f819f0846008c11280cb007e027c42e8d7d05e2040409882a101cd026636f809905c21c849d0870126ba4c7a04cc0230132032c006813105e60bc402888910456466c1068005284a17c442c83030b5a3bbc350829d0f22446412a825b28ae209c427820e8133436c0a0896505c2008c181800d0dbe008c11482210b3e3a6480d8535172e3c5a049ca1524de2f2a015c0232cc604c4311863f0c72032c361802b1e6e457a015c2e30046282c8c8893116ee40a43718358801b0c8c015802301262164098800d05a63c62006c00d1fc63e0a015c0930056066c667832300460f2c04c822505e20d6498c87a91ef9026617083031e31024e0118093079608b4015819b06463d440708f891f960004392813906b2080431c88c11ef2038c2338f8c81273d4419182f10dc600ac0cd8f890126087411287751eda398c8248f5106460bc402890db015209645b5409380560c8c7c482f1021e01447a886e30336436c05488171f9600048cd82e3297500ae04c88b3064600ac06882110126333c1788f511cc60144087904921b6016c2ea812f1cd63a6ca3884c5233619044568296813300ac04c80d186464c7a04cc32301260904108802b199e0bc47318051021e436c02d9259038a1754097836913760f1490581170cd23e0a049c02b06460532015d1ed06460bc437186df0dca1ae4191802302620584091814b2aaa131418c82ad00560b841468225292e0d82015c6e30dbe1b9401180010e4a0d641f385631f05008e1918099012600ac01184290b52453c028812321b602a42629425082d02a618683cb0422016c56b4099a29e024c0158023085216a42b1809923ba04aa04ccccf2036014408780930056008c214814b015216a47dd814901a2169445c809881a317dc09540a98046024c01585a908523eec05480ad082a05242ea93bd01a208440c78333045e057a0a4c023012600ac2fa812a8047024c01591c3004609d40a482f1028e) (ReplayFast.packedGroup 6 0x942d6808302af04c40a6c171168504863128091036a4d3a078c131010603c45a1864d02422164312812f85a625e2090c08316861934048808f004a01d4aea80cb16760f0c8ec40f18b5a00940b88130810704c404180232b423a541248858810702442d6808f004a03c403a885902420cd4166814d0da2192c041813105c24d9409787e30d8a31dc63f817d109a1bec63d901f18fa1c642888467045a43940118b36829b0094078807510b204841668335012216b42b488c7026204bea3b82e11901048601280f100ea21640988e95067a008c56440f1812216b401280cb026201cc011817115910246048813105e616b40b8802481ab0cf44878130812313b4047802500461c5439180b308663c82047c0d50262023c42c80250472024403a80cb0d86188c0788121198a2d02090c0f1011e2164012807500e6032a078c131011e216401282390122190431c862315922b9c02b8ae881ab04c406a802509fa140409080f1012200945c78433141d04860478859004a08e459b843313e50356012808f10b208e44174091804a023c32f8858811f008c41781310cde024404785f1013a03841469554813b0ca4012408f804a023c194859121b6016a047c0d5004a1b6c048808f004620bc098866f0d7e04845a182d3067a04bc37d82f1051a113c67f95f728fa02748de412f804a1b6c38792808243009436d87130c7a0ca4011882f05e258ecaa093f1065a0b8c02880c30cc24a349b5931081ab009436d82448123023c011882f026219bc389870f004a18ec77d8b4315d2028c3238ee3118d023e01181310cde1c4c3878623004a192404780cb1df60c0c4bc80911682188457340918e1e04ba047c08f2b22213a047c1310c92188c718408d811e024493993cd20b900960468335011a1c240a68165067e216401281570606035436486ed0046088411481210c76391c3858ae115ce095c583822c82cb008c0a68121004a032c0bc810b0c724d4a0abc023029a284c090414d811a0094011966303ea0992090c025017f008c00b408d8046009400b8025011a02fc0118178817f02340128639004602fa08ec183054903fe3f1829f153102360128131044a008c046885900020cfc8a1886f0fa2059407f9151067a2cf40fb89f2801b08940118a21001903feac68164811b04c48a1808d071e21ba046c22500461b2419e81d7159100960128859004604c45a382d30daa0cf44878003023a285419b881301062f2c323858d011a56cc12980ff24f64a1c576408d804a008c5a3885902620cf408e8a15066e44f43e480cb0d8618b4960808d1ec22ee45d78731172904760988023004a216408e833515da284c5e582250c92228c065411d804a008c5a3885902620cf448780030daa0b4c409940d01062f2c28886470b1a04742e7882f29b60c3a08ec02510b2008c5a3833d02621b5416980830c8e503428888131796243c001863b2b66173c1348229160e0c3a07fc0ff004b008c0128baf168e0484065814d067a04745dc85152a5a0ddc4438a13104e20245e58ced06e63a941738299172904760908157029a1904065865d26a6091c08e8b6b142a01ec19b8f5e82af053409080cb0b0215fc5e58135000505365a3812101961b0c5768635067a00945d7813109e6125a090c001177200945d7833f0a2a0dda012c025142a0484576813100462d1c0a4c1d50f921ebc053c2c5166100960908aed0262008c5a381d50f920cfc06580a7004a499a090c02329d62d1c5dc8121142a0cdc87d87c91a9a0992090c0231fdd047693384f92cb22ee207fc62f10b102fe065811d0215009e255802680c3142c03040bb90ce0c42046c4f5108900860018a75067a02341128021026200042d38a6506aa51944ed8ab710362a5405d8227155902ee6839174811b089419f8003017e2994388800106aa276c55b8a750c7e2f74afd85110a2a19345568ac50b0e41541e38221029101ae16282fb03a9003605f8711000201d419f800d0c7e005c364858720aa26a471380ff029a1bac432886f0f5e1f44090806b058a0cd4ac6833b065a094c31b827880d7003436486eb10de1f44431901f10d61e7c0b2816b000a455c76c824f05de059c15e82d100d6055c6e18e591dce0d244ac902b017635d41fc846d0119048607f800d0d92000403a863f017e1c440a686eb10de1f4411482211352436c19f812101665664775816502d71bac436881f02d62b440c789dc82d70cf411993c51636245c4f541659592277c87d8ae282ab18dcab4414d8452088400690db093204840fd91970f465632090d4df02423caa07fc00d002e41541b982290442161c31f90db02aa191cad98619214e396ca37816b04ce048461b856f01fd02fe0a6863f017e161cb3581090c8e41541b9800d02aa267400686c900ea0cfc00093a502ca2d044ff8ad516e612b48ef416580ea0cfc00686c120aa0dcc2c380010c7e54940cd8ad102ca27ea0cdc07526a221bc3e8886d103e0cfc28a819b15924d544f9419ba74a18fc0c789f913ba1c54282829513e9063e256921482ab1b042c38075067e18fc4ce8a5302ca27220a7cb6922a64d420a6c63f017e161cb3581090c8e41541b98075000601d419f800d029a29d44ed8a652216221c3f58282829b01d4660800100722c844f88adb022f570487d40398002))) (q (ReplayFast.packedGroup 6 0x29c04f88570652018c24c80bb093a129c05e803f180e334461440bd952e3344551403f8652008c05e803f033203f4076823316b102f6012837b06520b7c0599077185d02ee19488570046029c04f8a8b17be1b0c05d86db007e22745f280b30c5a37ba031c32910ae008c053806317be286405d86c30db600fc44e8be51caa033205dca8b169605c45f040638652215c012809f017602f40c9943f01b600fc0318aa6817b02ec1948023013e02f44fc833d01fe44f451a803f024205d207fcce70f9102f627f80250176027c319842081770ca442b8023014e027c5178b67017a0cf405d81f103ee30a4261815119a24f947ad40bb80462d9c19480252276497c28887c90efa1fdc85f82a7034e06842238c07011205dc21186dd0976391424881451ce902e60d18610814f089405380670172468405d93068173008c0538067017202ec58b80efa91e401a05cc2e1162a28d406d8b6d0c2202e4045833d038e125a05dc1a3014e0b84011809f017603bc19e89f9159e474404581c7235903be89e87cd0e6e0a2a05dd16b14da1b5419e8cdf0c8e19243258aa905d22a9a053c06700ea2c5c51b8aad00462dbc0ea87c90f5e029c58b40b98c6e2c52033c067004607d2033c0bf017203bc364809f044a02ec376886510d61ebc39b80ff00ce279205dc9cf0d82027c05d91428173008c05c800b16cd02e60118025013e089408380010172273c55192ff14d902e6112914310de1f4405c89f9159e4d545b240b9844a027c05c82c5067a27947558b0c820f184405c8b6c81df501c005832316cd027e19b833513ca03bc51b8107145e07d48a18863203e1c24095809f146504ae3648787206503be09786db066e03bc20e8a3481df0cdc09780ef02561c240988325088627e44b48a328263041c19b8a2f0256501c1658a32825f04bc19b8a30825f04ac083870b0e120cdc517807313ca04bc4fc8057067a28cc74a8249146904be0838337145e08e419286df0a2e28d2095c337139d04861198a30820f0894077c337066a279204fd14310ca209ca2b809f066e28ba04fc7092286218c80f886521ce17e41128221298e492ca7980ee812749cc1318065a54608548df400b80160cf417981f5002e1b3c36086ed20464c84431886f10ce191c3df87d100ca0d348b183372b5a2902032c06513a60c2416289e9026a2902032c29b07fa0cf42fc833724be0734069805d0622195202ec7c5102a024c04f805d05fd002e19e82f3002e1ba42d6810700ca0af400586390e4a408c32385f30d35002e03282f303ea0cf469080170d9e036c52f89a5148a1bb48119321046618f419b886b10c6194c8a58837203e1efc13181cd001654d417f87e70ed20482032c2f303ea0cf469086cf02562914376833700c904ae1798107067a07d400b86cf0dda21bc3e8834d048e458a083c1f5067a34842d686cf002e1bb4811932110de191c3e8812b21f6146428a8a45144e28bc31c810713a626a48db8223046600145cc82ef193d04ae36786ed10de1f4443187bf10d620dc19e90230ca64c844c38a39066e497c1a681f300161da455782332a6a0bfc359812185da0b642db40f195a618c4078832f14e20ccc19d844081e306145698631066a1b248a384f316cd03a61be92a881ab008c010409d988e3002048c2630105023e68581ba81070cb4199833b02ee4db2012c025011e020c048872309860ca438086db013a06cc5d4409d8106009404887230652130c38086db00462d0419e8857171e027450784ff066e1f7411681510a3a4c4c89d817703e2032e9f2832e8123008c04840c9a77e12ec85e832924b24d9c08f810f0b221c449b581a8813b43040124091813a009404882252182598a048c091004a0ca401f8859013a0cdc19a80c90daa0cf406582f10236277c221911d14210276064833d013a02440128857065204c4059803f10b20b4c182903d2c362212064c0d510b2027459e80c901d204c41698025044a215c06581cb0166216c81e8d452b422d0a074c33713e6284c7f78b4329922cea064c0d510b22b240128857065202cc06440d5804a197c048409d8122009404e80d510b201d407480cb0c4e2d0a06ac62d0c62032c1128ac8813b1c2404880250db60cf436a809d01aa35dc5e485e7060605ec09540d5804a01d40749314813b024411280250db6032c316841d10b102460418b41067a024406586c31766009431992c12182283a048c02510ae020c5a08025067a01d442c80b3171e1b1498e822515cd020e078802301aa20cc098808312b6024419b89f2810704c401180830b5a05340124091804a027403a80cb01224aba04ec0d5110e020c2d688590ad2231c0978165013a048206ac023010602440ab8859025e05e40da80d5168505e60ab80830b5a231c2b4809d813a320a097c0830b5a231c42c80f10e1205e4097813082af03c4041802500ea032c0ab959f02f30cdc5084157804a01d406586c30046020c04885ad108a189c0ab41658046020c6508b4281e3008c0b280f101aa21620b2c0830b5a03c4463856910b2023c0128b4312ee2cf420b94c916763e14a0086f91ffd03c604780252baa05e459d80f10a2214546358b3c81e3009404795d502f22cec0b2864d00ea032c2bf80f10e121b441e1883a82f305943268025026201d42da80ca82cb) (q (ReplayFast.packedGroup 6 0x944034894719e20bbc87b8416801b009c00580bf21b608943749055001a0dcc36486ed10c6407c01b80930b0e08a41108dbb20aa1afc31d94df1b8e0b847ce8099058a019a04cd0550c76161c56c8ce92216144432395b319ba085c73f8e270dce2cb40dc813f1255024e00580bf004e003482a837321b600dc112822904420b847ce82d300cf43dc20b8f48806f089486d822904421b2406d806701b61b243768863203e18ec2c386c103ae024c6748037007e144465189c680cf075c5294027801602fc37480670132037401385f481bb3e0c0708416804f002c05f80dd00ce0884114863b0b4e028c01380250a1603cc82d82c70e69037604c8067001602fc374802701c203742fa40e1845218ec012905501c23e0c8eb8fbb0e65037600580bf004e019c11082290c7600942d380a301ba411407340dd801602fc11482210146169c112809905c2019c01285a901ba416c95180ff01e2002c11286c1004a12ac77893751b72463207fc221045202fc31d8b06804f002c112809905c2019c1108229017e1ba40128027082e3e0c2d385f5014616a406e905b254603c617a9548814718ec58389cc8133019c05f800b044a1ba4012833f046200044d486c92286009c002886f0fa2028c04c81d502d5028e374800b067e08949d280bf0462450c43787d100ce26a400280010166009401386c91c4a026431b816a80cf002c11090db045202fc2c38067007e3a648a1886d103e218c80f86e9044a0094051833f046200043738027016603c49d28e250c6e277490a8ad081e30bbc1108229017e18ec8858647193e2e62051c0a300ce00fc8a18863203e21943fb800b05de088411480bf0c76161c11286e9004a03c48e892130c6e18bc88594ff0c8e2c2466e8b07193503c68a1886f0fa221ac39b812d01e20cd40ea829516a903c657d8d59066e250c4f740a3a28621bc3e8886b0e6e21943f5800b044a02fc364863b0b0e009404c80db22d6075c9d98a568133002c11286e9004a0cfc00091e3278e009cab4863714a6297487d89c680cf450c005822521b602fc11482210d9218ec2c386e9004a131c033809301b60cfc00082eb278e009c0aa809880cf450c435873710ce002c11286c10146019c90994dd2afe19e480940678146131c0058225017e1b24374863b0b0e009419f823100020bac4f0802702aa019a051d14310ca1fdc64e80248133295c0d78a5c8127450c431901f03ae294c6748ca10a3a29840c38a5880cf009c8a188630f7e407c0b5915705a20b0400b8acb035e2b4200bcce9067a442c84a83fd0a3a148417f82ed0131002e012800b22862194413863306f21672005c00b002e18f4509809280171b04033800b13fa29c46dc8ad280cf005c8a18863203e019c72390b50546087c0b7888319d203c2033c025020e028c085833d0d9e1bb443787d110c6407c0338017069a03fca968e47007d028e0858025002e019c08386cf0dda21943fb8d3b1c8e028a085c025002e284c033410780ce005c5a78a71228612ac43787d101e24084ac686471f2e2b4a078c0170676568419680f100122df2033c00b13fa2d3c27f8337228612acab488650c461fdc08381f716e2042c0338b7d254a028a085c0172b420a5456941078016450c43787d10d9227f419b8a71002e452c8a895a115a503fe52f863926a6303c55740a3993a00fa024c33d014619fc9434015807e041c110863b002a044c07f87110b0e0f1c82a963f0066381c5808b9906fe47c427489370216191c34281e700020cfc1d68049065601b466387d70ab200347bf8cc10006035401c919682274154b1f802d005e151c848410b879a4dca083c03f0c7658fc08394df1b8e00b42a341078e22161c31d801525f2412427186bf0dc23e0c8278d7281ff18ec0d98075082e3e0a07ec62f0c96337a076c5a9004902ee131863d01730cb49f88cff05763ec2053c139221500fe01f90c101fa00fc05c80bb014e005c19f8b67067a18e49a98c291e26301c0768c331a1a195c924858d0dc256ec1349053284503b601f80b90176029c076833f01fa2d9c0a78aa481db03fc05d80a701da005a07fc0fd017200fc19f8b0e81fb02e405d80a7002e18e401f9353021502e605d80b9014e005a05cc0bb014e03fc53686cf01fa02e411281d714b503fe07e80bb0172029c8a1886510d61ebc39b80ff044a074c56740ff81fa0b4c05d914310de1f4436486510e12260207ec0b9014e02ec1128b15066a041a05cc0a7017600fc05c80db16da1b3c376886f0fa207545098b148173029c07e80ed017103f607e80bb0d9218b44c040fd814e02ec5b3910510de1f4407694ab0ca103b6509803e817b0de401240bb81da02ec61c8aad162e482416280bd065a0cec0a0958c817b00fc0768b17001202f462140efa89655ec9a4882481db00fc66780ec80fb205c089807c81db2dbc36a821d017630e40768be706fa00fc1118633130a284ca478c4119da209480f883919d20e2ca638c43000619049a9940f277e383a076c03f0446261428690b50252303410e8f2b1b7612640118d35291e30c4a488d4a8177089405d8c43162e02f601180ee81770cfc01f40a7999e00fa04fc37b0049019e360886510c621bc422901f0fa219c497b403f804a019c01f80a71872027c8d0837900c718cc83a403f804a) (ReplayFast.packedGroup 6 0x7cc43a8807002e024c0bd40178a3a005c8cf400b801601b2030c00b00c100de0058036813b002c04e400f8016003a070c00b01c1028e00580a281ab002c06a4133801604ca01cc00b00710086005802080f7002c03d424380163fe203cc00b00f10906005824c847f002c1aa423980160d2a063c00b018d062600581888007002c001423780164d6a118c00b1c7508be0059464845b002c8fe422780164b2210fc00b20c1084600591a0841f002c81b420d80163b92101c00b198108060058b7a83f7002c5b541f58016438a0f9c00b1c4507a6005940e83cf002c5ba41e380161f820edc00b2409075e005915a83a7002c77641cd8016424a0e5c00b151d07160059538837b002c79641bb801652920dcc00b298906d600594888367002ca3441af801636a20d6c00b138906a60058bda834f002c61341a3801630520d0c00b13b5067e0058a3e833b002c528419b801627c20c9c00b149d06460058c00831f002c631418780162e0a0c1c00b189905f600589c082f7002c612417980162d5a0bac00b156d05c60058afc82df002c59a416b80162c820b2c00b1665055e00588f682ab002c627415180162de20a7c00b15b505360058b848283002c585413980162a8209ac00b14c904c60058a74825f002c515412b8016280a090c00b1529044e0058a228217002c60141078016254a07fc00b044a47f2079c00b158903c60058b350c922cca073ce69007d0376217803e817f0bc41918d0a817318e472380090171029637180e281270dd41e5408f8f3200fa03bc4e3007d013e85a8205217612fc121804f0f7501b65c294c9170501869898c24806f300404e93e2802f0cec801964e801f01dc01f808f006e003c60d80172b423d2c965401780ee003c3978c1b00c2005c523850b011e198c62d803f18b2024c4f1400f80c2005c523800f017d018600b8a4700c23124047806d183644dc443880900ee333c0528a132661023e00b8a47157e01dc594808f014a46ec9ab408f9652005c5238abf00ee00dc07380dd0e5e46ec047403780ee00da073c335212637da00bc077002e02946248bdd011f008c5bf401783222afc03b808f002e47f4ad08e2d229e091c2218c5b1d2a000a00bc9ad011e064403b822301224b1c5fc803f09ea0cdc7ea8875110e201c41c8017021e5414716803318b2531c00193bf0e5e4cc200bc337135a023c03b822301222fe47ea88870f921f04963803f09ea2afc8a78b7f067a5144885913d057a0b44160864718b6005c3928641048e092c5b58383257245343b58d108123048c10e90f6811f2afc03b8b292126023c9638f5126762dfc39791ba811f01dc01f84f5066e03c203bc0e7011e024452383370e622afc5fc92c709fe3d843e480f1165253ac62d82d3227a514419d807681e337dc55f40e7989203c460d80e7067a2dfc04891291ffa33947a88bf881e3039c19e886116fd039e04891291892291c19b89ad069e1f1c80f91371836038496090ad258d03865e791fd2126098c965821d04461532048c9ad01220266283818525d24a6c7f7892d04ba0e942948dd32a624172048c507030a06b4974408f8a062f3c331909280db333c5bf90b517f201b40308c490132430ca068887101202645bf8abf0a660b1401f8b290532024495c406d80c2312419a8b29216a2fe4667811b16fe3fbc01f936d010605dc862808e80c30cf49ab400f81ce316ca4180a300da1c3c00790b500c22fe462c92b901c1003e0369483007e13cc05180e718b605dc06e8b290c8a4c74166833506762114427833d16fe0cb430693d117f219dc00740e7a90600fc06e850b0cc61c942918b2918b24ae427980bf066a05dc88b8ab3101e109c2688fc117f102fe03680bf18b619040119509015a07fc9e040bfa90600fc27980dd06660cbc19d931d050e2ca2036d483007e01b494e80be80db4d4c62d9483007e13cc05180dd02ee060407390b117f2109c07884cf24ba0ee40368b29263a1c5c429406d8302098c135806d0c3a03dc2c695dc81e300fc27989ad101e21ec19a8b290446284c1308f8a81cf4d4c62d94830146316495c80e1216a2fe2070c64902ee00fca7c9433101a203c355883f111a4e7c95e40bfa6a6316c28584f3014602fc60d80dd263a2ca426389ad2596316495c94410006184c11193bf06c9037685892c6817f13cc26384650da61474989871d02ee221c44788090fa24cc49658abf2b1a2ca2051c62326a62f3a04cc5410a2214640528ce3183501de5bf8c5b157e0b4c03b8a47065a49cc1298c591b5219244bc80030dc632348738fd521c22fe42be910c80ef520c9758c1b18b21b4c32480768127221c404933080cf3dac7b284cb1c850176169909f227900f66948024806f13cc01f400b8046002a013c137091637e2006c9cd13ed002e00580bf0b0e436c3748027001a169c01b8231045208846dd812325e2551201bc025001602fc013800d0dd217d402e80370d92075a01bc025001602fc013800d0dd217d402e90db0452088405185a7265e089401b93c714a6271c01e845b14b900de11282e121b60b4c01b87a110de450a02ed0db0452088405185ad044a0b842d3932f0bf21b2406d86ed10d6218c437879f203e1efc3e8803705820b141688ad913de0cf4674910b24be0ff432a81cd00b900de2d382210452)))) (q (q (ReplayFast.packedGroup 6 0x284c2778017001606e44438809031906e628a8ce8836705dc0d980bb002d06ce112800f09e6001c2c0818d101a20fc95581fc831b0f0c68b91b529f2068c85a80cc830b001c19740f781ee36c209fc623038a0894a0c413382a604140c6411d85e2089408e800f04a6098c7a28016823b4fbc19980f52be10426045814e80ef055480581a680d3040c03b405f83ee319201dc0dd02061172010c3ff0155005602f858701fa4f3cb1f8069015e00540c192a3065e056c019826927e1005603480ad0b0e03f49e7801502b6542200ad63f23e209a401980fd002a161c9e78075000600842c380fd279e01d466e8647044a0cfc3688109071a045c119803b0b71045e03a82030072053a084c5a7064d01a60348659030e3372034c5872c7e01a408481850239042607e83330426099c01980c5030652dc0c440698b0e03f49e7963f00d1008603a802080d3056c017802d2a12496409f40158b0e03f49e78075067e18fc2c380030002089406a8203002a1c44b3581090c8e00e40b5819b022e053a030c2c50d19005603a863f2c7e161c11081b30006035400080fd0d7e1b44112833f0b561c5400a82ef037207bc03b8cdd0a2211dc323868500c201a438c80031112223c3ce87d1049e08cc0999151029d06e607e815b1f3d06ce08194df043106ae1dc9049000500961d880248327131c29d4191898e449a0c7c4c707ad00fe272803e831b139c01f418b89d200fa0c4c4eb007d061e1e6803e830b062c01f4183879e00fa0bec3c9007d05ee294803e82cb149c01f415b831a00fa0a9c185007d052621d803e825b10f401f41058a0e00fa081c505007d03fe281803e81fb10d401f40f38da611c2064d0db019103be36880fc80b7164402d408d89e6104a040c081011903a61e1851d04690386279900881af282487040bf8422074c39881b28177001c9394099847e008c04c82250406024c0fb82c5025650340ea85190a2a150c3e4812f007e211436290ad0225026611f8151033e08940a4816a812707dc0cd40659ce21bec746406385aa0092030c40f0049001e0318f510176018c0498225001e005c00380610c82436c03282e701320ccc1b9803f03d205dc95440bb80c6001c32090b500c9024e0318f51049101b62138fcc80c7018405980070676436c1998225044608740bb800f00c602640c0803f006601b405d801726261d4400193bf007e07a407481a880db333c031c00700c20cec320806500c653448a74063844a4b1c007821d04460ccc86d854d01c2040c00b80631fd20df40778002800f098c477800680c701b4066402b860e019a003c06104c60cac159825300561904011834519fe08940f68af1001e035c01f8093050a001c0df81290e22018a049c017036602fc04940d790e2018c38884e7241e139205fc017098e14548938fea81271604313819f00f70cdc5f9406da582044a030c06100da01ec32093530cba4a9400081fb012646fc8e68333202e16ec2f9409380c201b432093530e4a468c000800f04a6098c00b8dfd2696361203dc64126a61c948d18dfd0d4501b60308641254a0004007865d26a64b6c129826303f6005c1088ced104a20e488d81530311018e00b800f0d3e191c0fd8d8480c301841a182dd0209018632092a526a6468c0008063068900ae0ef802b261a00ac320806100024d4c95280638646453c18093e080c3077c0158ccf127d00ae030802b03be190419183451a1606ac0e8402b805601840ef86410416035c0ad8291065602fa030c02b03be190489c820b01ae0a4419580231a1500ae39286411be641442aa856504121a7a00bc02b044a005a015c06103d605ec036818f0056064c03d81831a8e018a03dc0170cba0182015c061005613e401280230942061c19e8d4a80db03cc0308017001e18cc169806d03260b9c1b994d480db03cc16986330d86018419b850128a2018e7a8818680830cf4803401782ca005c0c782cd03760cd4020834d0f9a1cdc09680f2802f018c24c801703260594030806d0306008c0c38bdd0e7206f2031c01703260594280806d030607dc031406d8a020cd4000800f07361edc9c080f280c70cd42a78041867a008c0c3402ba2e2060a00bc02b007e018419f800f0d86078c0b28335005213cc43a88072162005c0bd402b80c20cfc00780410055018603081b901fe0186030803f03221b140368193041e3d843e4806302ca01ec0c3833d21f6060ca7580f31916063a03dc06302ca0644362806d03e6083c0c98061007e01eca75818325820cec1cb81cf02f501ee079806302ca064403681931ec21f240f98061007e05f40c7913d05a60cec1968f7d064610ec96988ef0396540a031c1910d8a01b40f9820f00c501b6036816500c200fc0c886c500f64a6c19d849701e501ee27e819080db018401f817d013101860c8806100da131c0de8183084e1b1403d81931246514c960407b999e060c3628187067a4b049b6819302ee00a419780832a120a1408d800680db08b411281b880c3018403681e3000206ea036c06102ca0cd40c884f10d8a018e422870d0f921edc1de80f280c30644036807b09e21b1403082250cca003c0f9837d00c501860798187067a05f40c78c8b121e064c001850b0446184c40b821d15ae01840bb83331a164f9a036c07b032213c4362817d199e) (q (ReplayFast.packedGroup 6 0x18d43618009066605dc19a8df728b214540ba4019805a04941788055009a007c00c801d0a1a50a40b3906a8063002c00980290c721c4c016801f0032007401b802b001e18d4361804d20d6076c0f883350e1a1f441a9402d8016004c01490db006201dc016822a8063002c00980290c72076c01b802b001e18d43618891065a0ceca33402d805a00c42ca8032806f02cc005802909e6058c01b40138086436c00580470a16148c17081db040a046c94a801303f617dc79840478016013a019c03304d2268c30f840b0155010e007800b04fa126402180770e1e19140a9850b21b60cbc1999487056600748988339037e07fc6e98dfd02f615c2021c017001e00ac2799528805700ac005804702de00040078db50932010c03e815302ee00ac000800f0a16148c00b800b216201b40b8407d8056142c291809c808f333c015850b0016011ca848d0b015a485a023c00b199e053c19e882f0c5e19bc0238003026a00ac0ab817702a606042799313028242c49df81711b8e003c03680a7002e191c9714049815647fa023c00b008e333c0a74047801604d4015850b05e6081408d833d252a070c487809702de02bc2918e28806f054c06e81270a1a054c01b84db022a44c2015c00b005200ac3938ccf001602e2015c00b02d600ac03b92290a2a0084667814f067a4db40bb8083065e542409a8215001252dc57f82271e8d00ae00580290c4618e431d800b001e05bc0148049029e0cf40ed813501de011c00181711a7a2a440da802a80933d44005800f02de05c402381348043002c0b8802126a60cfc03e80b3001e01cc00140218242002c0b8810b0592008400186d10c961f8c427820d0f5e502c19d82710659008608581210016436c010850b041a01241029295021a205a024c00b02e20b24318802302f2204c02480168103401c19e802302f1008603e810b001605c403b8029019a163428a81210592020410682e1281a05e471786e30d7e00842048f46810301f400580290b1a01dc0668515016605c430c8647041a042c09080810d4a1c6444587370fc502060859477024101f60058a07283101de0a990db020a1c5403b8081013a136c01b807d025a0cbc1998033056607e203ec105006e136c01f856100f90276005908c81034d4c00580c102f604cc1dc8187080e102c1979509002e0714a43833b290251040014077820a002c014808100ee061c099818b0822464a040d5bb066501de082800b005200dc26d807700fb199c086803280ef041403b813303c246ba03bc00b0052041401b84db00ee193c70b803325460ccc073812d0c2e4f3cb344077818a077c19740378292060c0c5402ba71214340a980dd0316136c09381831c15002e00586650a16436c015817f030200dc1958077002e18f403e8341010246ac82c9295011324ec05289d680fb18f486d930d220203da03bc02b001600dc195833b02a605fc0bb8665044a003c2fc802319fe0d1498695f7056e064403b807d02224f5c1e18649071643a47c0407d8b02189c1368649078608eca198f431e0a3b84290851f020e0b5c17e40778056002c01b817f00460d1415b85f90cca33fcafb8225001e189c19d818102a605dc86d8077078651040018223102e536a03bc7fb034d00de005803700ee108c69a4077865a00ac0a98177044a003c1298263002e160403b40378056054c0bb800b0cca08940079273065a005c1298581006e01de58181fc806f005c213810b013a1ca4873884f11ae0482015c32f001600ac0448225001e4b2c00b85810cca144403b90db00fa108c199825304be07f46dd8841006e203c158407d801600ac044850b0c2601f2044c1ed21b6142c333878f08a2081c2ad855f2a124174206803c80fb002c332822500564b2c0f685110676003ca84801707b20ccc12981cb1fc100ae005802b1a6a002c102807d0016142c0df80e92a1202240058225014601dc00780810666005c129858103fa21043f884f32a3903a611281fa80fb002c0ff800b0a1626340df402ba5960ccc12986bd0d760cec03b800b0cca0894007807d01d210dc1b19227086203ac0798647013a178c1be802a81e7003c00b8581035e094c2ff883d107e20a444580f30402278c33d81a881e7094c6c240eb802e003c00181cb0da23b32074c00b21b60ccc12f82850a160e1a03ec36d031d01de00590db0a160cbc111861306660d9412e8149031600fc0be81ed1ba654c46ea400b8016054c0c2800b020a054c3938715065e089400780770c66002c0828153067601f412f8289037e070468581df01d604cc0c591af029204b407440eb802e0ee4a2080030dc6471ca8083d301ce03a608c907880fb054c19940778016054c965400b80164b2c0058185044a003c00b863309e603a400581ad02aa14541e19431000603ac0a6833304a6097c88d8841101e088c03b807d15ad03ae1e18515044a003c2c086c30daa03cc35a93b7065e203c19d888d2a5903a60058225001e03ac00b8649031a0f0c0748f81034620f485a88290cf603320c6c0170c92089400785150666094c94e8fe081d74b2c005c1b3001605540bb82250e4e05d416980eb216a48a44cb81b50bee0a347a940eb844a003c0ba862d043e0334213957b0eae213c00b80eb11ad03ce1e1884701e6109c0d390b50215002e66781b302ee) (ReplayFast.packedGroup 6 0x8405f81cd001e1b0c24b82030016004409c80bf001e1b0c24b800b233e03740919547047100860e68203017e003c361800b002205040cd910f0da64b040f8912302d614447d64019839a080c05f800f0d86006200ec16f0116067200dc0630b4e00f200ac0dd00d1004e0b585190281002e001801b0026001c05f800b021606740b783370d8a036c1138dc48017001c05f80130016044c19b8121002a05c417082d307ca08dc0e3400b8026001c05f86c50016075c00a820307ca066a005c6c5000e02fc009801b0016005400e8c8b0d8a4c7409a401d86760cbc0bb8013002a076c00380bf00360cdc36294510e1a1e140d280230211002e08083370d8a001c05f80130036005417881db06460f9481e833d029d001e667800b0042001c00482291c52046c10280af012e491a009c0030025005e61a81dd0356009a009c01b003a080c05f8017258e216c4158013001e08f40b88db90225005e00e82030026006c000801702e2044c12180cd058a00a40fb83e101b2342449f8c64802f0074009801b04061b1400b8029817e37da00fd2ab192d004e0908135066a13f400982308037000c0fa81cd0c6e05c400bc00102d60074009819b028214640498bdd19ca3ff40a740078042002c0144003801602fc112800f002a006c00f802b005a000c0cf80cd066e005c313809f004d000e00780170b02189c00580bf00f6001c197815b002e003c01780fd00160684003801704460cc40058a9d0006370402c812a805f002c08980fb025d00b60918015000e0cb412f801f065e056c111810301ba0894007801b002e1604313800b017e11841b98e0700d2008c2cc80270a222094016901f19d100ae07f8662803f0054003832d04a600ac0bb8225001e006c00b8581001602fc017833703fa2104407951f29f2007a017c015000e0cb4129802b02ee0894007801b002e189c070401f803e0044089402d866e04aa015c1850029006e05d80158016005401592cb003603d4028802e8037005400d91ab04c600aca3592730c7a021c178830b22f247fc8e38f7c80370054015801b005a0bc2017d2cb04c651ac8f7863d010e24ec13589d7036e4b32016d2cb04c651ac31e808701ea012c044401b802a00ac965826328d618f4043800b005a006c017815b012a02c4024402da4e60c2c071804d127500ae01592a300160054131863d237e005413194b4805749cc00a401f866e04ba00ac015044a06bc00b800b003e00ac324822f066e029c095402b803e0054112800f002e16040d786c3001602fc42d8875107e407c8708253001602fc19680d706761b540958c8b0261007e112801f039615a42f7869c803f005486d800b1efa0c8c969811d0291005611281af001e1b0c00580bf033a0cdc42d882b002a005c7a8820119d9005611281af001602fc00786c3033a0cdc42d8737035a053419e92c102aa088c0488201017e005c839822f066e067403c88d680270054010802900261c4c016803300560cd400484f10d8a008400b813f0e1a21d441c801f084e1b145598177006d007e00480130c7e00ac011801e806f0f0c046947f257900ce00a8013001218fc01580110102042a016c0fd02ca054c01f4015805a000c00a90db017e080c0ed82e1006600dc0b78073001e161c702801102161b140b781db029a18dca284037802a00b401c86c503ea00da01cc01503b6080c0168003002204841a88e9522ba05e201bc1db000602fc101885b0e6e4a82019c003002e06ec0e58569190200ca016c02d0b0a1a4c86d93bf1b8d00b600a80bf0022003c96381e7005a005c101885b006e1cdc137813501e2235a016c01503ce004496393bf0dc2163434986bf01fa00b4129826921b602fc10181db007251440274039817e080c816403781b637dc0b74015806e005437090490b1a343435f8023042e028200ac053006e010c00a8587008e436c00882031c0a000c06a805500d600e40bc81512826191c213851503ee135c66e405580d604aa029c0370086161c00a804721b6066c0b5851517ba38140a740438022010a027c963029d010e00180bf04060734007857f258e216c41583a10085011e00180bf00020734007857f04062fca021cc3502e100de00b90db006e1bbc0078203017e4aba01bc0110406000c01b801700460354021862b00b2053a021c023040600dc00b864d00ae045a01bc017017e4b1c0f1803390b6086c43a402780de005a008c1eb044a048c0138857270e004420b81db05c23d22018c1090255004600880278b4e0efa008c12325e212d41c08123270e4b4438881030b42004401886e12436009c0c981e12b11009e31f94df085a3d44248848d004e021405a93f08063048c9688711270e18fca6f885700220cfc0ec803102da125402981e1127e1a8a018c123270e18fca6f838125a2040c2d08137006200dcb1f8032806f1c448b3921102d219b481d4031816e2d6a016d3ef2be20cca010c0090c76004e0158335005618dc00e8ccf005a053400581db00ee004c01084f10d8a0f94015402d803a002c0ed8077002600842788196803f1f440a681d501b5007619f80088033076c81e40138a1a436c0048229265e008c094837f04423bd2004c013006e00ac00786350d86002c00481db066a3712004c03100ee00640108427002600dc005802b001e))) (q (ReplayFast.packedGroup 5 0x3b4006815d2182008c0a5882f000a12646668011000e004c19696bf1eba003c65c819519f233d423680d307f20342009c0010006130c0118cff25461062008c0231c2233dc7378f6b1ec6072423680cf07f202a40688f0d042a3d5a006c00100061bec178815d02c2043c25d802302961bd4004882f000a1bdc86d86bf20e2376402d859f0a7242a48e3800b0be203b4136866f1be633240d8938b001a0cac03880111c2233dc7378de71e19004600086fb0932001c00783490329003e00280251c263c3caf1885e801b000437d8189006a019c0128f7107b63632001c0010046000c19490c10021000e00090db0046215c19490bd2182043c0018075044a21f46e385a70b4a167c4858013001e38a400680150e2a1bcc8e38879082e02c4884801a802b000438887010a1e0dc2009c001217a0ca4011801525e9000e00090bd0652008c0018013002b53642b380448027000442b832905be0e0c3918cd1217a050c6f991dd04e6056417191e901d9000e0008329217a043c08f90c110ae008c41790db001e4fc4109963b24b2000c38083130526236c39085f1082e016c8e780ed258a4422001c001217a436c19480232182003c9f8821324b258ec08f815f0016215c35d86b901be1dbc001401180221b740cc80c9027617c4a84832123cd00461788147028a4afc065400f815e377488481728017008c10a81e48007000437986db0dba002c3b5869f02e60394001400b80021bcc36d86dd027a175c91d8370800f001c669400988ae0c4a003c001004a39cc03f8064800757f4a2d83708003000c1128009002e002c0918003001e00040038011002614440da801502060374047803b0772026c1b981670032067c04581dd0c6e026463240198012005c00581230022000c0078001002606d401d8167011e0dcc003810301ba026c28c80c7025e017c7e1401380260024001800f0002001c005802300220cf40a8812b0262090403040138012000c0078001000e002c008802327ae1c7444787d10026563411f4013800e080c1a740098006003c00080070016008c00880130011005e855800a801f001c101802303ea003c0b78135029e0cf402e400f800e008c007801d008200c2007c00f03ea0b840ed8007040602fc011814d067a514463c8c672546490a007c1f505c2076c0038203017e071c9804009833605ac5ee814e800700240018019002e00840e68203001e076c013833b0d86007a013c0bf001e1b0c1f2819c8043006419e814f1ea2002a00bc0190016005c19e8f51029d005e0e68203001e005c05f86c31bee068200bc00f017a073410180bf001e1b0c00b40198032) (q (ReplayFast.packedGroup 2 0x419480031f0500160008003065249b4000832905e201440018023082e484439080750cbe4fc4005963b02be03e43f640038002008c00186fb0dea0bc402884bb021e00143bc88db0186084c9f840058002000c37d82f102c2130c01186f5001203b40028af12a11001600080030df60bc437a800902c2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41144 : (runProg 6 (evenMask 217) (s41144,get4 s41144 0) p41144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7849 u52 52),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z4962,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2010 71),Z5784,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2743 u61 61),(R Z7225 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z5133 u84 84) u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2228,Z6529,Z2228,Z2228⟩,⟨Z2910,Z7457,Z2910,Z2910⟩⟩,⟨⟨Z440,Z4339,Z440,Z440⟩,⟨(R Z1363 u28 28),Z5278,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6845 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R Z3120 u122 122),(R Z7673 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u93 Z631 93),Z4642,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1758,Z5501,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3455,(R (R Z7760 u28 28) u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5018,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5809,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2771 u125 125),Z7264,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4076 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5163 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z6735,Z2247,Z2247⟩,⟨Z2929,(R Z7486 u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u76 Z481 76),(R Z4482 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1393 u89 89),Z5296,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u63 Z2417 63),Z6866,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨(R u126 Z3301 126),(R Z7700 u40 40),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z675,Z4679,Z675,Z675⟩,⟨Z1805,(R Z5677 u100 100),Z1805,Z1805⟩,⟨(R u82 Z2596 82),(R Z7014 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3515,Z7779,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5042,Z961,Z961⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨(R u126 Z2813 126),Z7346,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4142 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1187 32),(R Z5184 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u76 Z2284 76),(R Z6759 u40 40),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7597,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z535,Z4564,Z535,Z535⟩,⟨(R u93 Z1590 93),(R Z5449 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3353,(R Z7721 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),Z4716,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1877 38),(R Z5696 u100 100),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2644,Z7100,Z2644,Z2644⟩,⟨Z3574,Z7804,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z5068 u84 84),Z1056,Z1056⟩,⟨(R Z2187 u122 122),Z5866,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2864,(R Z7434 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),(R Z4206 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5250 u100 100),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2339,(R Z6813 u40 40),Z2339,Z2339⟩,⟨(R u121 Z3058 121),Z7622,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4599,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),Z5477,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z6927 u40 40),Z2490,Z2490⟩,⟨Z3415,(R Z7740 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),Z4927,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1942 38),Z5763,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2664,(R Z7153 u40 40),Z2664,Z2664⟩,⟨Z3653,Z7827,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R Z4994 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u71 Z2018 71),Z5791,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2748,Z7241,Z2748,Z2748⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1112,(R Z5148 u84 84),Z1112,Z1112⟩,⟨Z2234,(R Z6609 u40 40),Z2234,Z2234⟩,⟨Z2914,Z7468,Z2914,Z2914⟩⟩,⟨⟨(R Z462 u12 12),Z4350,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,Z5282,Z1373,Z1373⟩,⟨(R u126 Z2386 126),(R Z6851 u40 40),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 Z3192 62),Z7684,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z638,Z4650,Z638,Z638⟩,⟨(R Z1762 u100 100),(R Z5664 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),Z6991,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R (R Z7764 u28 28) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5024,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2093 57),Z5817,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7273 u40 40),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4087,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5168 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6741,Z2254,Z2254⟩,⟨(R u57 Z2936 57),Z7581,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4494 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5301,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2429,(R Z6874 u40 40),Z2429,Z2429⟩,⟨Z3318,Z7705,Z3318,Z3318⟩⟩,⟨⟨Z679,Z4686,Z679,Z679⟩,⟨(R Z1815 u100 100),(R Z5682 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u82 Z2605 82),(R Z7020 u52 52),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3524,(R Z7787 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z5047,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2160,Z5841,Z2160,Z2160⟩,⟨(R u63 Z2827 63),(R (R Z7360 u28 28) u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4159 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,(R Z5210 u100 100),Z1195,Z1195⟩,⟨Z2297,Z6764,Z2297,Z2297⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7605,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z575 76),Z4570,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u32 Z1614 32),Z5464,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2477 u64 64),Z6893,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3372,(R (R Z7725 u40 40) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4906 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1908,(R Z5702 u100 100),Z1908,Z1908⟩,⟨Z2648,Z7117,Z2648,Z2648⟩,⟨Z3615,(R Z7811 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u93 Z1067 93),(R Z5092 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2196,(R Z6061 u28 28),Z2196,Z2196⟩,⟨(R Z2875 u127 127),(R Z7442 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5254 u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2346 u125 125),(R Z6824 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3071,Z7627,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),Z4610,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,(R Z6941 u40 40),Z2497,Z2497⟩,⟨Z3425,(R Z7744 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5768,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z2697,(R Z7158 u40 40),Z2697,Z2697⟩,⟨Z3671,(R Z7833 u40 40),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4998 u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2023 71),Z5797,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2757,(R Z7249 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z3903 u84 84),Z290,Z290⟩,⟨(R Z1126 u94 94),(R Z5153 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,(R Z6721 u28 28),Z2238,Z2238⟩,⟨Z2921,(R Z7472 u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u76 Z470 76),Z4359,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨Z2401,Z6857,Z2401,Z2401⟩,⟨(R u126 Z3202 126),(R Z7691 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨Z1770,(R Z5668 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2548 121),(R Z6997 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,(R (R Z7768 u28 28) u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z5031,Z922,Z922⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2787 62),(R Z7283 u40 40),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5173 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,(R Z6746 u52 52),Z2269,Z2269⟩,⟨(R u57 Z2945 57),(R Z7589 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4501 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5307,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2438,Z6878,Z2438,Z2438⟩,⟨Z3324,(R Z7710 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z685,Z4698,Z685,Z685⟩,⟨Z1822,(R Z5687 u100 100),Z1822,Z1822⟩,⟨Z2632,(R Z7028 u40 40),Z2632,Z2632⟩,⟨Z3530,(R Z7794 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3828,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5054,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2171,Z5853,Z2171,Z2171⟩,⟨(R u63 Z2840 63),(R Z7378 u40 40),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4170 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1199 32),Z5215,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2319 u61 61),Z6775,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7612,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4579,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5468,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2481,Z6897,Z2481,Z2481⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4914 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1919 u102 102),Z5754,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2655,(R Z7126 u52 52),Z2655,Z2655⟩,⟨Z3619,(R Z7818 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨Z2212,(R Z6309 u28 28),Z2212,Z2212⟩,⟨Z2882,(R Z7446 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z398 1),Z4239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),(R Z6834 u40 40),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7634,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4624,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨Z2501,Z6964,Z2501,Z2501⟩,⟨Z3441,(R Z7748 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7166 u40 40),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3677,Z7837,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5803,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2766 u125 125),(R Z7254 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4056,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6727,Z2242,Z2242⟩,⟨Z2925,(R (R Z7481 u40 40) u52 52),Z2925,Z2925⟩⟩,⟨⟨(R u76 Z477 76),(R Z4474 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1388 u89 89),Z5292,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u63 Z2407 63),(R Z6861 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7695 u28 28) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4667,Z663,Z663⟩,⟨Z1789,(R Z5673 u100 100),Z1789,Z1789⟩,⟨(R Z2581 u52 52),Z7006,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3506,(R Z7774 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z5036,Z940,Z940⟩,⟨(R u121 Z2125 121),Z5826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2800 126),Z7300,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2275 76),(R Z6754 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2955 121),(R Z7593 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4506 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1520 62),(R Z5445 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2450 u127 127),Z6884,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3337,Z7715,Z3337,Z3337⟩⟩,⟨⟨Z696,Z4704,Z696,Z696⟩,⟨Z1871,(R Z5691 u100 100),Z1871,Z1871⟩,⟨(R Z2638 u52 52),(R Z7063 u40 40),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3545,Z7800,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5064 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2180,Z5858,Z2180,Z2180⟩,⟨Z2854,(R Z7421 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R Z4180 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,Z5219,Z1205,Z1205⟩,⟨Z2330,(R Z6791 u52 52),Z2330,Z2330⟩,⟨(R u57 Z3033 57),(R Z7616 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4590,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2486,(R Z6912 u40 40),Z2486,Z2486⟩,⟨Z3388,(R Z7734 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z4918 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1923,Z5758,Z1923,Z1923⟩,⟨Z2660,(R Z7147 u40 40),Z2660,Z2660⟩,⟨Z3645,(R Z7823 u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z5129 u84 84) u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2222,Z6497,Z2222,Z2222⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6841 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3115,(R Z7644 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z620 u29 29),Z4634,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u38 Z1724 38),Z5492,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2505,Z6975,Z2505,Z2505⟩,⟨Z3447,(R (R Z7752 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u32 Z778 32),Z4958,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2719,(R Z7178 u28 28),Z2719,Z2719⟩,⟨Z3710,(R Z7845 u40 40),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7852 u52 52),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z4964,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2012 71),Z5786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2744 u61 61),Z7227,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1103 82),(R (R Z5134 u84 84) u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2230,(R Z6565 u28 28),Z2230,Z2230⟩,⟨Z2911,Z7461,Z2911,Z2911⟩⟩,⟨⟨Z447,Z4342,Z447,Z447⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3121 u122 122),(R Z7676 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4643,Z632,Z632⟩,⟨(R (R Z1759 u100 100) u102 102),Z5504,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2518 57),Z6985,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5019,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨Z2772,(R Z7267 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z315 7),Z4082,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5165 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z6737,Z2248,Z2248⟩,⟨Z2930,(R Z7568 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4486 u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5298,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2418 63),(R Z6867 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R u126 Z3302 126),Z7701,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z676,Z4680,Z676,Z676⟩,⟨Z1808,(R Z5678 u100 100),Z1808,Z1808⟩,⟨Z2598,Z7016,Z2598,Z2598⟩,⟨Z3517,(R Z7780 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5043,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2151,Z5835,Z2151,Z2151⟩,⟨(R u126 Z2816 126),(R Z7354 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4144 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1191 32),(R Z5185 u84 84),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u76 Z2287 76),Z6760,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7600 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,Z4566,Z545,Z545⟩,⟨(R u93 Z1591 93),(R Z5450 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2458,Z6890,Z2458,Z2458⟩,⟨Z3355,Z7722,Z3355,Z3355⟩⟩,⟨⟨(R Z704 u94 94),Z4723,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1879 38),(R Z5698 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2645,(R Z7105 u52 52),Z2645,Z2645⟩,⟨Z3575,(R Z7808 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5070 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2188 u122 122),Z5869,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2872 u127 127),Z7436,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),(R Z5251 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2342 u125 125),Z6814,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3059 121),(R Z7623 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4602,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1694 65),Z5479,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6931,Z2491,Z2491⟩,⟨Z3417,(R Z7741 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),Z4928,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1943 38),Z5764,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,⟨Z3656,(R Z7828 u52 52),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R Z4995 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2019 71),Z5792,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2749,Z7244,Z2749,Z2749⟩⟩,⟨⟨(R u38 Z267 38),Z3884,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u82 Z1114 82),(R Z5149 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨Z2916,(R Z7469 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4351,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨(R u126 Z2390 126),Z6852,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u62 Z3193 62),(R Z7688 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4651,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5665 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7765 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5027,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2781 62),Z7275,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5169 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R Z6743 u40 40),Z2256,Z2256⟩,⟨(R u57 Z2939 57),(R Z7583 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4495 u100 100),Z493,Z493⟩,⟨(R u93 Z1487 93),Z5303,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2431,(R Z6875 u40 40),Z2431,Z2431⟩,⟨Z3319,(R Z7707 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4687,Z680,Z680⟩,⟨(R Z1816 u100 100),(R Z5683 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2607 u122 122),Z7023,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3525,(R Z7788 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5048,Z976,Z976⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,⟨(R u63 Z2830 63),Z7370,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4162 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1196 32),Z5212,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2310,(R Z6769 u28 28),Z2310,Z2310⟩,⟨(R u57 Z3020 57),(R Z7607 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4571,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 Z1620 32),Z5465,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6894,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3373,(R Z7726 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4909 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1909,(R Z5703 u100 100),Z1909,Z1909⟩,⟨Z2649,Z7120,Z2649,Z2649⟩,⟨Z3616,Z7812,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,⟨Z1072,(R Z5093 u84 84),Z1072,Z1072⟩,⟨Z2198,Z6269,Z2198,Z2198⟩,⟨(R Z2876 u127 127),Z7443,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,Z4231,Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5255 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7628 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4614,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),Z5484,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6960,Z2498,Z2498⟩,⟨Z3427,(R Z7745 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z4932,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5769,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2703,(R Z7163 u40 40),Z2703,Z2703⟩,⟨Z3672,(R Z7834 u40 40),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4999 u100 100),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2064,Z5798,Z2064,Z2064⟩,⟨Z2758,(R Z7250 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z294,Z3939,Z294,Z294⟩,⟨Z1129,(R Z5154 u84 84),Z1129,Z1129⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨Z2922,Z7473,Z2922,Z2922⟩⟩,⟨⟨(R u90 Z472 90),Z4362,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨Z2402,(R Z6858 u40 40),Z2402,Z2402⟩,⟨(R u126 Z3207 126),(R (R Z7692 u28 28) u40 40),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,Z4659,Z653,Z653⟩,⟨Z1773,(R Z5669 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2550 121),(R Z6998 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,Z7769,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z5032,Z926,Z926⟩,⟨(R u121 Z2119 121),Z5823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7284 u40 40),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4103,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5174 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2271,Z6747,Z2271,Z2271⟩,⟨(R u57 Z2946 57),(R Z7590 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4502 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5308,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2440,(R Z6879 u52 52),Z2440,Z2440⟩,⟨Z3326,Z7712,Z3326,Z3326⟩⟩,⟨⟨Z687,Z4699,Z687,Z687⟩,⟨Z1827,(R Z5688 u100 100),Z1827,Z1827⟩,⟨(R Z2634 u52 52),(R (R Z7029 u40 40) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3531,(R Z7796 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5058 u84 84),Z1023,Z1023⟩,⟨Z2173,Z5854,Z2173,Z2173⟩,⟨(R u63 Z2842 63),(R Z7413 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4171 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1200 32),Z5216,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2320 u61 61),(R Z6783 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7613 u40 40),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z580 76),Z4581,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5469,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2482,Z6898,Z2482,Z2482⟩,⟨Z3384,(R Z7730 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4915 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1920 u102 102),Z5755,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2656,Z7127,Z2656,Z2656⟩,⟨Z3620,Z7820,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3868,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1090,(R Z5099 u84 84),Z1090,Z1090⟩,⟨Z2217,Z6345,Z2217,Z2217⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R Z7448 u28 28) u40 40),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4243,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6837 u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3102,Z7636,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z597 76),Z4627,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨Z2502,(R Z6966 u40 40),Z2502,Z2502⟩,⟨Z3443,(R (R Z7749 u28 28) u40 40),Z3443,Z3443⟩⟩,⟨⟨(R u32 Z761 32),(R Z4954 u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7167,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3679,(R Z7842 u52 52),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5805,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2767 u125 125),(R (R Z7255 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4063,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5160 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z6729 u52 52),Z2243,Z2243⟩,⟨Z2926,(R Z7482 u40 40),Z2926,Z2926⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4475 u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1389 u89 89),Z5293,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u63 Z2409 63),Z6863,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7696 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z666,Z4674,Z666,Z666⟩,⟨Z1790,(R Z5674 u100 100),Z1790,Z1790⟩,⟨(R (R Z2582 u18 18) u52 52),Z7009,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3509,Z7776,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,Z5037,Z942,Z942⟩,⟨(R u121 Z2126 121),Z5829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2803 126),(R Z7302 u40 40),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4115,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5179 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2278 76),Z6756,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4554,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1553,(R Z5446 u100 100),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6885,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3341,(R Z7716 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z699 u94 94),Z4709,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u38 Z1873 38),(R Z5693 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2640,(R Z7077 u40 40),Z2640,Z2640⟩,⟨Z3547,(R Z7801 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5065 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2183 u122 122),Z5860,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2855,Z7423,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),(R Z4182 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨Z2332,(R Z6808 u28 28),Z2332,Z2332⟩,⟨(R u121 Z3046 121),Z7617,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4593,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z6920,Z2487,Z2487⟩,⟨Z3390,(R Z7737 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R Z4919 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1931 38),Z5759,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2661,Z7148,Z2661,Z2661⟩,⟨Z3647,(R Z7824 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u18 18),(R (R Z5130 u84 84) u100 100),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2223,Z6505,Z2223,Z2223⟩,⟨Z2905,(R Z7452 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),Z4330,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5274,Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R Z6842 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3117,Z7663,Z3117,Z3117⟩⟩,⟨⟨Z621,Z4635,Z621,Z621⟩,⟨Z1726,Z5495,Z1726,Z1726⟩,⟨Z2506,Z6976,Z2506,Z2506⟩,⟨Z3451,(R Z7753 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z780 u12 12),Z4959,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1996 7),Z5779,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2735,Z7195,Z2735,Z2735⟩,⟨Z3712,(R (R Z7846 u40 40) u52 52),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R Z4992 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2013 71),Z5789,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2745 u61 61),Z7237,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z5135 u84 84) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2232,Z6569,Z2232,Z2232⟩,⟨Z2912,(R Z7463 u40 40),Z2912,Z2912⟩⟩,⟨⟨Z458,Z4343,Z458,Z458⟩,⟨(R Z1366 u28 28),Z5280,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6847 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3123 u122 122),Z7677,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u93 Z635 93),Z4644,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5506,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2535 121),(R Z6987 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,(R (R Z7762 u28 28) u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5021,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u57 Z2086 57),Z5812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2774 62),Z7268,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4083,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5166 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z6738 u28 28),Z2250,Z2250⟩,⟨(R u57 Z2933 57),(R Z7576 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4490 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),Z5299,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2423,(R Z6869 u40 40),Z2423,Z2423⟩,⟨(R u126 Z3304 126),Z7702,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z677,Z4681,Z677,Z677⟩,⟨(R Z1813 u100 100),(R Z5680 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u82 Z2599 82),(R Z7017 u40 40),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3519,Z7781,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z5044,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨(R Z2821 u102 102),(R Z7358 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4151 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u32 Z1193 32),(R Z5188 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2289 u100 100),Z6761,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7601,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4567,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5451 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2461,(R Z6891 u28 28),Z2461,Z2461⟩,⟨Z3357,(R Z7723 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨Z1885,(R Z5699 u100 100),Z1885,Z1885⟩,⟨Z2646,Z7106,Z2646,Z2646⟩,⟨Z3613,(R Z7809 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5071 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2189,Z6041,Z2189,Z2189⟩,⟨(R Z2873 u127 127),Z7437,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4219,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u96 96),(R Z5252 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2344 u125 125),(R Z6816 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z3060 121),(R Z7624 u40 40),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4603,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,(R Z6936 u28 28),Z2493,Z2493⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4929,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5765,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2693,Z7155,Z2693,Z2693⟩,⟨Z3663,(R Z7830 u52 52),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z4996 u100 100),Z811,Z811⟩,⟨(R u71 Z2021 71),Z5794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2752,(R Z7246 u52 52),Z2752,Z2752⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u82 Z1115 82),(R Z5150 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2236,Z6715,Z2236,Z2236⟩,⟨Z2917,Z7470,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z467 76),Z4355,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R u126 Z2393 126),(R Z6854 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7689 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4652,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1765,(R Z5666 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R Z6994 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R (R Z7766 u28 28) u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5029,Z917,Z917⟩,⟨(R u121 Z2112 121),Z5819,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2783 62),(R Z7276 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5170 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,Z6744,Z2259,Z2259⟩,⟨(R u57 Z2940 57),(R Z7586 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4498 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5304,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2432,(R (R Z6876 u40 40) u52 52),Z2432,Z2432⟩,⟨Z3321,Z7708,Z3321,Z3321⟩⟩,⟨⟨Z682,Z4688,Z682,Z682⟩,⟨Z1817,(R Z5684 u100 100),Z1817,Z1817⟩,⟨Z2613,(R Z7025 u52 52),Z2613,Z2613⟩,⟨Z3527,(R (R Z7789 u40 40) u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3826,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5049,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2162,Z5848,Z2162,Z2162⟩,⟨(R u63 Z2836 63),(R Z7372 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1197 32),Z5213,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2316 u61 61),Z6772,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3021 57),Z7608,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4575,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5466,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6895,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3375,Z7727,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z4911 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1911,(R Z5705 u100 100),Z1911,Z1911⟩,⟨Z2651,Z7121,Z2651,Z2651⟩,⟨Z3617,(R Z7813 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z5094 u84 84),Z1076,Z1076⟩,⟨Z2207,(R Z6273 u40 40),Z2207,Z2207⟩,⟨(R Z2877 u127 127),(R Z7444 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5256 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2348,Z6831,Z2348,Z2348⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7630 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4615,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5485,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,(R Z6961 u28 28),Z2499,Z2499⟩,⟨Z3428,(R (R Z7746 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),Z4933,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1949 38),Z5770,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2713 u100 100),(R Z7164 u40 40),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3674,(R (R Z7835 u40 40) u52 52),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5000 u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2076,Z5800,Z2076,Z2076⟩,⟨Z2761,(R (R Z7252 u28 28) u40 40),Z2761,Z2761⟩⟩,⟨⟨(R Z295 u102 102),(R Z4051 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2240,Z6725,Z2240,Z2240⟩,⟨Z2923,(R Z7479 u40 40),Z2923,Z2923⟩⟩,⟨⟨Z473,Z4363,Z473,Z473⟩,⟨Z1385,Z5289,Z1385,Z1385⟩,⟨(R u63 Z2404 63),Z6859,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7693 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z654,Z4663,Z654,Z654⟩,⟨Z1787,(R Z5670 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2551 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,(R Z7771 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z930,Z5033,Z930,Z930⟩,⟨(R u121 Z2121 121),Z5824,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2790 62),(R (R Z7285 u40 40) u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4107,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5175 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2272 76),Z6748,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,(R Z4503 u100 100),Z519,Z519⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5310,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R Z2448 u127 127),Z6880,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3333,(R Z7713 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z689,Z4702,Z689,Z689⟩,⟨Z1833,(R Z5689 u100 100),Z1833,Z1833⟩,⟨(R Z2635 u52 52),(R Z7030 u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3533,Z7797,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3830,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1044 u29 29),(R (R Z5061 u84 84) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2175,Z5855,Z2175,Z2175⟩,⟨Z2848,Z7415,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4175 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨(R Z2321 u61 61),Z6786,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7614,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4582,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,Z5470,Z1659,Z1659⟩,⟨Z2484,(R Z6899 u52 52),Z2484,Z2484⟩,⟨Z3385,(R Z7732 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R Z4916 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1921 u102 102),Z5756,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2658,(R (R Z7132 u28 28) u40 40),Z2658,Z2658⟩,⟨Z3642,(R Z7821 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3873,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1092,(R Z5100 u84 84),Z1092,Z1092⟩,⟨Z2220,(R Z6409 u28 28),Z2220,Z2220⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7449 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨(R u62 Z2358 62),(R Z6839 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3105,(R Z7638 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z598 76),Z4628,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u38 Z1713 38),Z5490,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2503,(R Z6969 u52 52),Z2503,Z2503⟩,⟨Z3445,(R Z7750 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u32 Z772 32),Z4956,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u7 Z1992 7),Z5775,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7168 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3707,(R Z7843 u40 40),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5015,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z2080 u102 102),Z5807,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2769 u125 125),(R Z7256 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4074 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5161 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,Z6731,Z2244,Z2244⟩,⟨Z2927,Z7483,Z2927,Z2927⟩⟩,⟨⟨(R u76 Z479 76),(R Z4478 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1390 u89 89),Z5294,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u63 Z2413 63),(R Z6864 u40 40),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7697,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,Z4675,Z667,Z667⟩,⟨Z1791,(R Z5675 u100 100),Z1791,Z1791⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7011 u40 40),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3510,(R Z7777 u40 40),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z5038,Z943,Z943⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2807 126),(R Z7322 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4123 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5180 u84 84),Z1182,Z1182⟩,⟨Z2280,Z6757,Z2280,Z2280⟩,⟨(R u121 Z2961 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4559,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5447 u100 100),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2452 u127 127),Z6886,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3351,Z7717,Z3351,Z3351⟩⟩,⟨⟨(R Z701 u94 94),Z4711,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1874 38),(R Z5694 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2642,(R Z7097 u28 28),Z2642,Z2642⟩,⟨Z3550,Z7802,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5066 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2185 u122 122),Z5863,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2857,Z7427,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R Z4183 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,(R Z5248 u100 100),Z1224,Z1224⟩,⟨Z2334,Z6810,Z2334,Z2334⟩,⟨(R u121 Z3047 121),Z7619,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4594,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1675 1),Z5475,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z6925,Z2488,Z2488⟩,⟨Z3412,(R Z7738 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),Z4922,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1933 38),Z5761,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2662,Z7149,Z2662,Z2662⟩,⟨Z3649,(R (R Z7825 u40 40) u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1100,(R (R Z5131 u84 84) u100 100),Z1100,Z1100⟩,⟨Z2224,Z6517,Z2224,Z2224⟩,⟨Z2908,Z7454,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z431 65),Z4334,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6843 u28 28) u40 40),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3118 u122 122),(R Z7668 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z625 u29 29),Z4636,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u38 Z1729 38),Z5496,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2507,Z6981,Z2507,Z2507⟩,⟨Z3452,(R (R Z7754 u28 28) u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z785 76),Z4960,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2740 u61 61),(R Z7197 u40 40),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3713,(R Z7847 u40 40),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,(R Z4993 u100 100),Z799,Z799⟩,⟨(R u71 Z2016 71),Z5790,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2746,Z7239,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1109 82),(R (R Z5136 u84 84) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2233,Z6597,Z2233,Z2233⟩,⟨Z2913,(R Z7466 u52 52),Z2913,Z2913⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4347,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1372,Z5281,Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6849,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 Z3191 62),(R Z7681 u40 40),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 Z637 93),Z4649,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5663 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2538 121),(R Z6990 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,(R Z7763 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z909 82),Z5023,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u57 Z2089 57),Z5814,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2777 62),(R Z7270 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4086,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5167 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,Z6740,Z2253,Z2253⟩,⟨(R u57 Z2935 57),(R Z7578 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z484,(R Z4492 u100 100),Z484,Z484⟩,⟨(R u76 Z1430 76),Z5300,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2428,Z6870,Z2428,Z2428⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7703 u52 52),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z678,Z4683,Z678,Z678⟩,⟨(R Z1814 u100 100),(R Z5681 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u82 Z2602 82),Z7018,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3521,(R Z7782 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3823,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z967 u84 84),Z5045,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2159,Z5839,Z2159,Z2159⟩,⟨Z2825,(R Z7359 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4154 u84 84),Z334,Z334⟩,⟨Z1194,(R Z5190 u84 84),Z1194,Z1194⟩,⟨Z2295,(R Z6762 u52 52),Z2295,Z2295⟩,⟨Z3018,(R Z7603 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z574 76),Z4568,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 Z1608 32),(R Z5452 u100 100),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6892,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3359,(R Z7724 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4904 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z5700 u100 100),Z1897,Z1897⟩,⟨Z2647,Z7107,Z2647,Z2647⟩,⟨Z3614,(R (R Z7810 u40 40) u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5090 u84 84) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2194,Z6057,Z2194,Z2194⟩,⟨Z2874,(R Z7439 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5253 u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2345 u125 125),Z6822,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3069 u127 127),(R (R Z7625 u40 40) u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4607,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6939,Z2495,Z2495⟩,⟨Z3424,(R (R Z7743 u28 28) u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5766,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2694,(R Z7156 u52 52),Z2694,Z2694⟩,⟨Z3670,Z7831,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4997 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2022 71),Z5796,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2755,Z7247,Z2755,Z2755⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨(R u82 Z1121 82),(R Z5151 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2237,Z6716,Z2237,Z2237⟩,⟨Z2920,Z7471,Z2920,Z2920⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4358,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨(R Z2396 u102 102),Z6856,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3201 126),(R Z7690 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨Z1767,(R Z5667 u100 100),Z1767,Z1767⟩,⟨(R u121 Z2547 121),(R (R Z6996 u28 28) u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,(R Z7767 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z5030,Z919,Z919⟩,⟨(R u121 Z2115 121),Z5820,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7278 u40 40),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4095,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5172 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u12 12),Z6745,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4500 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5305,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2434,(R Z6877 u40 40),Z2434,Z2434⟩,⟨Z3322,Z7709,Z3322,Z3322⟩⟩,⟨⟨Z683,Z4695,Z683,Z683⟩,⟨Z1820,(R Z5685 u100 100),Z1820,Z1820⟩,⟨Z2629,(R Z7027 u40 40),Z2629,Z2629⟩,⟨Z3528,Z7791,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5052,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2164,Z5850,Z2164,Z2164⟩,⟨(R u63 Z2839 63),Z7377,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4167 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨(R Z2318 u61 61),(R Z6774 u40 40),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3022 57),Z7609,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4576,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5467,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6896 u40 40),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3378,(R Z7728 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4913 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,Z5753,Z1914,Z1914⟩,⟨Z2652,(R Z7123 u40 40),Z2652,Z2652⟩,⟨Z3618,(R Z7815 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1078,(R Z5095 u84 84),Z1078,Z1078⟩,⟨Z2210,Z6305,Z2210,Z2210⟩,⟨Z2878,(R Z7445 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5268,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2351 62),Z6832,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7633 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4623,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6963,Z2500,Z2500⟩,⟨Z3430,(R Z7747 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z754,Z4934,Z754,Z754⟩,⟨(R (R u38 Z1950 38) u40 40),Z5771,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2714 u84 84),(R (R Z7165 u40 40) u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3675,(R Z7836 u40 40),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z5012,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5802,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2764,(R Z7253 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u102 102),Z4055,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5157 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,(R Z6726 u40 40),Z2241,Z2241⟩,⟨Z2924,(R Z7480 u40 40),Z2924,Z2924⟩⟩,⟨⟨(R u90 Z476 90),(R Z4473 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨Z2406,Z6860,Z2406,Z2406⟩,⟨(R u63 Z3231 63),(R Z7694 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨Z1788,(R Z5672 u100 100),Z1788,Z1788⟩,⟨Z2560,(R Z7004 u40 40),Z2560,Z2560⟩,⟨Z3505,Z7773,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z5034,Z938,Z938⟩,⟨(R u121 Z2123 121),Z5825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7288 u52 52),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4111,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2274,Z6751,Z2274,Z2274⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7592 u28 28) u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4504 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5444 u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2449,(R Z6881 u52 52),Z2449,Z2449⟩,⟨Z3335,Z7714,Z3335,Z3335⟩⟩,⟨⟨Z693,Z4703,Z693,Z693⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5690 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2637 u52 52),Z7045,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3534,(R Z7798 u40 40),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨Z2177,Z5857,Z2177,Z2177⟩,⟨Z2852,Z7416,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z362 71),(R Z4178 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1202 32),Z5218,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2325,(R Z6788 u40 40),Z2325,Z2325⟩,⟨(R u57 Z3032 57),Z7615,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4583,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6900,Z2485,Z2485⟩,⟨Z3386,(R Z7733 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z4917 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1922 u102 102),Z5757,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2659,(R Z7133 u28 28),Z2659,Z2659⟩,⟨Z3644,Z7822,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨(R Z1097 u18 18),(R (R Z5128 u84 84) u100 100),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2221,(R Z6493 u28 28),Z2221,Z2221⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7450 u28 28),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨(R u62 Z2360 62),(R Z6840 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3114,Z7639,Z3114,Z3114⟩⟩,⟨⟨Z599,Z4631,Z599,Z599⟩,⟨(R u38 Z1723 38),Z5491,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2504,Z6971,Z2504,Z2504⟩,⟨Z3446,(R Z7751 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z774 32),Z4957,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7170 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3708,(R (R Z7844 u40 40) u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z897 82),Z5017,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z2081 u100 100),Z5808,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2770 u125 125),Z7261,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4075 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5162 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6733,Z2245,Z2245⟩,⟨Z2928,Z7485,Z2928,Z2928⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4480 u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1391 u89 89),Z5295,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u63 Z2415 63),Z6865,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7698,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z673,Z4677,Z673,Z673⟩,⟨Z1802,(R Z5676 u100 100),Z1802,Z1802⟩,⟨(R u82 Z2590 82),Z7012,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3512,Z7778,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5040,Z958,Z958⟩,⟨Z2131,Z5832,Z2131,Z2131⟩,⟨(R u126 Z2809 126),(R Z7343 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4131 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 Z1184 32),(R Z5181 u84 84),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u76 Z2281 76),Z6758,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7596 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z532,Z4562,Z532,Z532⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5448 u100 100),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2453 u127 127),Z6888,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3352,Z7719,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u94 94),Z4715,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1876 38),(R Z5695 u100 100),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2643,Z7099,Z2643,Z2643⟩,⟨Z3572,(R Z7803 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5067 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2186 u122 122),Z5864,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2858,Z7433,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5249 u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩,⟨(R u121 Z3048 121),(R Z7621 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4595,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6926,Z2489,Z2489⟩,⟨Z3413,(R (R Z7739 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4925 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u38 Z1934 38),Z5762,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2663,(R Z7150 u52 52),Z2663,Z2663⟩,⟨Z3651,(R Z7826 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u18 18),(R (R Z5132 u84 84) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2226,(R Z6525 u52 52),Z2226,Z2226⟩,⟨Z2909,(R Z7456 u40 40),Z2909,Z2909⟩⟩,⟨⟨(R Z436 u89 89),Z4337,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1362 u28 28),Z5277,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2367 62),(R Z6844 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3119 u122 122),Z7672,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u93 Z628 93),Z4639,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6982 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,(R (R Z7759 u28 28) u40 40),Z3454,Z3454⟩⟩,⟨⟨Z788,Z4961,Z788,Z788⟩,⟨(R u71 Z2007 71),Z5783,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2741 u61 61),(R Z7217 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3716,(R (R Z7848 u40 40) u52 52),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41144 ok41144)
