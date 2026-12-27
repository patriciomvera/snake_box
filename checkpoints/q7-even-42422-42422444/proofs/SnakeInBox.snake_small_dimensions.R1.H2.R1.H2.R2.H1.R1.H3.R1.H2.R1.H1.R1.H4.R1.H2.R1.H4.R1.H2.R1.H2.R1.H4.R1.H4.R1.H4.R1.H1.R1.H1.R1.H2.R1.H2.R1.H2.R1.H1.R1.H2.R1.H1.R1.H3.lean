import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265050841112) (lf 90117) (lf 90117)) (node (lf 4228243495) (lf 981894675969933352) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879364) (lf 8412724209487914467392) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712007864) (lf 101165136379926) (lf 16712007864) (lf 16712007864))) (node (node (lf 647199) (lf 1080969471201902616) (lf 647199) (lf 647199)) (node (lf 94905178124558541550665754) (lf 8265006130714777223212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1053965471798083680) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 127555160375332) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 1080958479038808108) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 8412580088802280210486) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 101164197519368) (lf 131407277777123) (lf 131407277777123)) (lf 3375445)) (node (node (lf 88858040197222780681601030) (lf 1117012564825276506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128657491853515) (lf 954875283671515194) (lf 128657491853515) (lf 128657491853515)) (node (lf 8855504637150434525356) (lf 1071984263790706696) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441021))) (node (node (node (lf 1597587) (lf 13690535960) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 1053958868151468072) (lf 16174686381) (lf 16174686381)) (node (lf 14967005335) (lf 1008918480139583560) (lf 14967005335) (lf 14967005335)) (node (lf 1818814) (lf 1044942875756363798) (lf 1818814) (lf 1818814))) (node (node (lf 1812111379) (lf 981901273039798296) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 981896880496263212) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401323032608) (lf 8634058127770183745620) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789))) (node (node (lf 990879889489084556) (lf 112162669559866) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1008918478931623990) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 828739306377019400) (lf 136904835916005) (lf 136904835916005)) (lf 3440993)) (node (node (lf 1333091880732491784) (lf 819749693805658152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854107422429315212) (lf 8412697184591615311930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171728) (lf 8781316788803793485836) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 819749693805658123))) (node (node (node (lf 13221666949) (lf 1026915279751708696) (lf 13221666949) (lf 13221666949)) (node (lf 12550824083) (lf 1053968763756265512) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 8634058121173113978952) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 747685501624156192) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074117) (lf 1053967664244621336) (lf 46730922074117) (lf 46730922074117)) (node (lf 1441187619047702560) (lf 8486484153190006341676) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181459491) (lf 9150639019429028773972) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 1044949474168406058) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293663) (lf 1053947876390813760) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503777987) (lf 9150566945342316298294) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1044923083607244808) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 102266125508770) (lf 112162400288808) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192777) (lf 9150639005135377612858) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 1044942875085275148) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 954868679756480519))) (node (node (node (lf 352267) (lf 112162668757016) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 9150404810258172526636) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 9150666034429723279432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856673923078) (lf 125354795368488) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5570601027) (lf 9150666019036560490540) (lf 5570601027) (lf 5570601027)) (node (lf 13134604253569890156580) (lf 8634103170363527299168) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 126457528680550) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 8043645209526441345082) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 1044931879700398088) (lf 7584194667) (lf 7584194667)) (lf 3424627)) (node (node (lf 90673421238059478307602444) (lf 1035930175722176552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933395) (lf 1053954475876499520) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 1044942875622146068) (lf 1859795) (lf 1859795)) (lf 136353133035527)))) (node (node (node (node (lf 548871) (lf 116558702215192) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 1117002666804314152) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 9150593972437638709312) (lf 14832804037) (lf 14832804037)) (node (lf 1007725) (lf 1044926383081701398) (lf 1007725) (lf 1007725))) (node (node (lf 1319053) (lf 1008916274136809496) (lf 1319053) (lf 1319053)) (node (lf 105015911211163) (lf 8855301941074556616748) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513787934) (lf 1053967670821339236) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227943) (lf 114361557975076) (lf 3227943) (lf 3227943))) (node (node (lf 102265051635858) (lf 900819991501799478) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111478853827) (lf 9150449851752004452406) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 882796794684669990) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)) (node (node (lf 12215181474) (lf 1080987066341130336) (lf 12215181474) (lf 12215181474)) (node (lf 112713566560397) (lf 1035940076964331578) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 666609713080860684) (lf 62129856929839) (lf 62129856929839)) (lf 3383707))) (node (node (node (lf 872488965) (lf 126450682626072) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 1026940568519524392) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 1080976074177642568) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 1044957169407737878) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 1053958868151468056) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148527) (lf 1053954474534322220) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304993) (lf 8486511196778003169364) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 1026922980091658298) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 1080976072969682998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1044916486537379848) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)) (node (node (lf 32438613270563) (lf 112161729118248) (lf 32438613270563) (lf 32438613270563)) (node (lf 6376005711) (lf 9150566947541339553850) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792527724592) (lf 6493929530858903093260) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 112161729118219))) (node (node (node (lf 319495) (lf 864791188308672536) (lf 319495) (lf 319495)) (node (lf 1458324) (lf 1117024657037197352) (lf 1458324) (lf 1458324)) (node (lf 104576584825608357357961242) (lf 8486511190180933402696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 127554086535200) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1080992560946429976) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 8412724198492798189612) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 8634085152666482901082) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 127555698294832) (lf 3277119) (lf 3277119))) (node (node (lf 1297089473536073758) (lf 954873082634993736) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245323) (lf 101164196855816) (lf 131407546245323) (lf 131407546245323)) (lf 3285391)) (node (node (lf 128655344099490) (lf 1026920777309929512) (lf 128655344099490) (lf 128655344099490)) (node (lf 123709085556937) (lf 8043681241621995257920) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 6493929535256949604372) (lf 958563) (lf 958563)) (lf 112163608395787))) (node (node (node (lf 147335430619140) (lf 1026922976333217816) (lf 147335430619140) (lf 147335430619140)) (node (lf 828762948696850582) (lf 7822257251347178405932) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321749) (lf 1035944476218802260) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 8191237162221244547104) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 136349911810088) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 7822257256844736544822) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681093) (lf 8855473106447699329120) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 1044949475510583358) (lf 3293511) (lf 3293511))) (node (node (lf 1017911383730471075) (lf 981901277469032532) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8560226109437932765320) (lf 8633941019886220738618) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194605) (lf 909828288926007304) (lf 7584194605) (lf 7584194605)) (lf 3375481)) (node (node (lf 96768634470540) (lf 900825483422728232) (lf 96768634470540) (lf 96768634470540)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 5903651740395191353366) (lf 991349) (lf 991349)) (lf 1008922871206674439)))) (node (node (node (node (lf 286739) (lf 128653330300952) (lf 286739) (lf 286739)) (node (lf 62125695672361) (lf 125358016593960) (lf 62125695672361) (lf 62125695672361)) (node (lf 990909030104334484) (lf 9150611986836148224064) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 1044931880639922198) (lf 892989) (lf 892989))) (node (node (lf 1450121) (lf 116561923440664) (lf 1450121) (lf 1450121)) (node (lf 104466155389082) (lf 8043681230626878980140) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843423) (lf 1080990368097239142) (lf 1843423) (lf 1843423)) (node (lf 3408169) (lf 127557308121124) (lf 3408169) (lf 3408169))) (node (node (lf 119859250946194) (lf 1008906382558887990) (lf 119859250946194) (lf 119859250946194)) (node (lf 125908377182403) (lf 8265042165009354391606) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 127555160940592) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 126456052375714) (lf 1080989265364385892) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301325) (lf 8043735281518988918842) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090855) (lf 828743704692031500) (lf 132507192090855) (lf 132507192090855)) (lf 100059182202891))) (node (node (node (lf 2483134469) (lf 819749693805658136) (lf 2483134469) (lf 2483134469)) (node (lf 1499315) (lf 1035951066443415592) (lf 1499315) (lf 1499315)) (node (lf 2040033) (lf 8412670170690432434248) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 1044923084815204378) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1080983764853276696) (lf 10403111059) (lf 10403111059)) (node (lf 12953575611) (lf 8265096202707324796972) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 8486529211176512684116) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1044942876830105638) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 1116994972639232058) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 8412670160794827784246) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803273) (lf 1044917586049024008) (lf 136905372803273) (lf 136905372803273)) (lf 3506533)) (node (node (lf 58827831861283) (lf 1026915279751708712) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 8855446063959214129210) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074417) (lf 1044923083875680268) (lf 132507192074417) (lf 132507192074417)) (lf 1053936877918584839))) (node (node (node (lf 40134926082057) (lf 1008906378532012056) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503578662) (lf 918834391084875820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 8486529204579442917448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 7305676353091263610912) (lf 3260685) (lf 3260685))) (node (node (lf 14295474325) (lf 100066027552808) (lf 14295474325) (lf 14295474325)) (node (lf 869299194036617376) (lf 9150593961442522431532) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 8855464095949909688410) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 1044949474571059248) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454621) (lf 1035937875927810120) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 9150611981338590085174) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 1044926382142177288) (lf 131407411765419) (lf 131407411765419)) (lf 3408241)) (node (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 8633977051981774651456) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 6493974571253223391252) (lf 974899) (lf 974899)) (lf 1080973869248479243))) (node (node (node (lf 13758734477) (lf 1116994970222805016) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184567) (lf 8486340038001930223660) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1008926176989413466) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 101166210138148) (lf 3162395) (lf 3162395))) (node (node (lf 1261025489527685140) (lf 900814493943660588) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235342531) (lf 8486340043499488362550) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603460) (lf 9150666047623862812768) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195211) (lf 8781560015069509140550) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 1053958871507091540) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 7822320309438543102010) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726093) (lf 1044939576281907208) (lf 15906726093) (lf 15906726093)) (lf 3473785)) (node (node (lf 129754184654988) (lf 1008911876090232872) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794259) (lf 8855392024062220468288) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447)) (lf 1053965465221332999)))) (node (node (node (node (lf 1204357) (lf 100059182333976) (lf 1204357) (lf 1204357)) (node (lf 11216124826914795126824) (lf 136353133035560) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1827015) (lf 9150639008433912496192) (lf 1827015) (lf 1827015)) (node (lf 1933532) (lf 891813891356016662) (lf 1933532) (lf 1933532))) (node (node (lf 1712305) (lf 126457528238104) (lf 1712305) (lf 1712305)) (node (lf 4362575917) (lf 8633977040986658373676) (lf 4362575917) (lf 4362575917)) (node (lf 53332555735073) (lf 1117024662674407536) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162411) (lf 1044928583178731558) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 1080963976596946998) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 1044962122311188646) (lf 630578717038575624) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244383)) (node (node (lf 26940786647049) (lf 1117019161895043174) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 8634031091878768312378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268774) (lf 7453151215494289850380) (lf 131957436268774) (lf 131957436268774)) (lf 126454307012619))) (node (node (node (lf 10000343173) (lf 112161729118232) (lf 10000343173) (lf 10000343173)) (node (lf 12550856883) (lf 1035953265466703912) (lf 12550856883) (lf 12550856883)) (node (lf 136354475966664) (lf 9150539933640156676168) (lf 136354475966664) (lf 136354475966664)) (node (lf 3514795) (lf 1044926383350136858) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1053965465221333016) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 8634112170965712289876) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 828759099868315690) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 981890282352754752) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 9150539923744552026166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465800) (lf 6125039683181291503624) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424615)) (node (node (lf 102815948431523) (lf 1116987273641295912) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 9150611983537613340730) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 7305703363693911605260) (lf 132507057660081) (lf 132507057660081)) (lf 954863182198259723))) (node (node (node (lf 9740205152083657170950) (lf 1080963973643681816) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101717107957911) (lf 8412535047308448284716) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867210) (lf 8855473093253559795784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 1044931881311010848) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 13691486248) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115221553312) (lf 8634112148975479734316) (lf 106115221553312) (lf 106115221553312)) (node (lf 59930162520133) (lf 8855491117547673960538) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 116561924030548) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 9150666024534118629430) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458493610) (lf 1044928581165465608) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506545)) (node (node (lf 26941055082509) (lf 954865381221548072) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 981896881838440512) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 127553281228820) (lf 811091) (lf 811091)) (lf 125358016593931))) (node (node (node (lf 112711552966797) (lf 1008911876090232856) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638710399019) (lf 7379562415175108132908) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 1080983771027472474) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 127554757672996) (lf 3326235) (lf 3326235))) (node (node (lf 50031738707987) (lf 1008900885000749100) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 9150666049822886068324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 1044957173300052048) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 1026940572277702746) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 8486403096093294919738) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177901) (lf 1044946173351772168) (lf 16175177901) (lf 16175177901)) (lf 3219847)) (node (node (lf 7449485359) (lf 1080969471201902632) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8486484164185122619456) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 1044923084546768918) (lf 206716307161204) (lf 206716307161204)) (lf 1080990361923141643))))) (node (node (node (node (node (lf 155653) (lf 105563585773592) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 1008916274136809512) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879316) (lf 8486511185782886891584) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007723) (lf 127553415446550) (lf 1007723) (lf 1007723))) (node (node (lf 647215) (lf 1116998268757737496) (lf 647215) (lf 647215)) (node (lf 94905178115550791936065562) (lf 8412580083304722071596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 1080987069562355808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326241) (lf 104465953177636) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 1116987276057837612) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953868501719538221060) (lf 8486367065097252634678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643271) (lf 936823497136144392) (lf 128108608643271) (lf 128108608643271)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 1026943870812586080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173263995074) (lf 981896881435787322) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 1597603) (lf 116553870016536) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 1080980466318344232) (lf 16174817457) (lf 16174817457)) (node (lf 14161600663) (lf 1026932878649098312) (lf 14161600663) (lf 14161600663)) (node (lf 15973728446) (lf 1044943975268007958) (lf 15973728446) (lf 15973728446))) (node (node (lf 1812127763) (lf 1008922871206674456) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 1008918478260535340) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321437) (lf 8855419056655101018196) (lf 15101321437) (lf 15101321437)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 954865386053599290) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1026932877441138742) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 1044912088490803208) (lf 128108608659657) (lf 128108608659657)) (lf 3473761)) (node (node (lf 1400875) (lf 837764092583575592) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8486484160886587736122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171696) (lf 675616912335618060) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 864785690750451719))) (node (node (node (lf 882786900221427845) (lf 1053936877918584856) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12416606357) (lf 1117019159478976552) (lf 12416606357) (lf 12416606357)) (node (lf 52232909905995) (lf 8855419050058031251528) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 792721498568949792) (lf 3227913) (lf 3227913))) (node (node (lf 1243006692703223812) (lf 1080989262411497496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11806208975238779502624) (lf 8634058105779951190060) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504023779) (lf 9150666041026793046100) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 855785096081817648) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293657) (lf 1080969474155085888) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457260597442) (lf 8412724203990356328502) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609034) (lf 747672307484622856) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441003)) (node (node (lf 128654404575394) (lf 954863182198259752) (lf 128654404575394) (lf 128654404575394)) (node (lf 1513262256791076936) (lf 9150666026733141884986) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1085498367650955440) (lf 1044949472155140108) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 954868679756480523))) (node (node (node (lf 614411) (lf 954865381221548056) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 7084387488397454164012) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 981901280690258004) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 127555698163744) (lf 3227925) (lf 3227925))) (node (node (lf 10256632915856606773254) (lf 126454307012648) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 7084387493895012302902) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 8855464099248444571744) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 127557308973136) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 128656551936106) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742821) (lf 855785093397463048) (lf 7315742821) (lf 7315742821)) (lf 3473779)) (node (node (lf 97318390292621) (lf 1053944574500093992) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1080976073640771648) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 7453376399873705295892) (lf 1859763) (lf 1859763)) (lf 136353133035531)))) (node (node (node (node (lf 155659) (lf 123155772080152) (lf 155659) (lf 155659)) (node (lf 62125695688745) (lf 116561923440680) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 8486529200181396406336) (lf 14832803989) (lf 14832803989)) (node (lf 1007709) (lf 6494019608349008805910) (lf 1007709) (lf 1007709))) (node (node (lf 1450125) (lf 1035937872303685656) (lf 1450125) (lf 1450125)) (node (lf 102816351084699) (lf 9150449846254446313516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312102422429726) (lf 1080989268585611364) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260711) (lf 15570763812) (lf 3260711) (lf 3260711))) (node (node (lf 119857237680274) (lf 112162401124406) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907571876035) (lf 918844287360761910) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 127554489901094) (lf 128108608413863) (lf 128108608413863)) (lf 3539285)) (node (node (lf 15436406946) (lf 1117015863360159840) (lf 15436406946) (lf 15436406946)) (node (lf 130305886871693) (lf 1053954475473846330) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103)) (lf 2684551175))) (node (node (node (lf 2483101701) (lf 128649974317080) (lf 2483101701) (lf 2483101701)) (node (lf 3691405347) (lf 1080983764853276712) (lf 3691405347) (lf 3691405347)) (node (lf 1745097) (lf 1117004871196672072) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 7010483408616565243930) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1080980466318344216) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893667069982) (lf 1080976072298594348) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101206689) (lf 8634085149367948017748) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 1035930179346415674) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 1117004869988712502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 6493929528659879837704) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 58826892337187) (lf 954857684640038952) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 8412724206189379584058) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107241) (lf 828744804203675660) (lf 132507192107241) (lf 132507192107241)) (lf 954857684640038919))) (node (node (node (lf 581639) (lf 900819985864507416) (lf 581639) (lf 581639)) (node (lf 1507476) (lf 6863008545114027376684) (lf 1507476) (lf 1507476)) (node (lf 104576584816600607743361050) (lf 8634085142770878251080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 1117021358502264856) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389089) (lf 8486511174787770613804) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 8855446081551400173658) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 1044942877501194288) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225560) (lf 981894680399265864) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453641) (lf 8486529194683838267446) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245291) (lf 127552475922440) (lf 131407546245291) (lf 131407546245291)) (lf 3309935)) (node (node (lf 1417261) (lf 1035927976698888232) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007735) (lf 828744804740546580) (lf 1007735) (lf 1007735)) (lf 1026930672914726919))) (node (node (node (lf 1206988890263601156) (lf 1035930175722176536) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 855784546461073558) (lf 8043618180232095678508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 1053958874728317012) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 1044942876427452448) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 819749700650844204) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 8043618185729653817398) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 9150621011627589025888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 1044943978355015748) (lf 3342663) (lf 3342663))) (node (node (lf 55528088969251) (lf 1008922875233304660) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 936849886690279432) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 129754184655018) (lf 112163071459368) (lf 129754184655018) (lf 129754184655018)) (node (lf 14698586323) (lf 8412670166292385923136) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 7010456384819777716246) (lf 958565) (lf 958565)) (lf 1008922871206674443)))) (node (node (node (node (lf 548883) (lf 131951865233432) (lf 548883) (lf 548883)) (node (lf 62126769446957) (lf 126457528238120) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827027) (lf 8855473088855513284672) (lf 1827027) (lf 1827027)) (node (lf 761917) (lf 8781442895090918227990) (lf 761917) (lf 761917))) (node (node (lf 1712265) (lf 119860458373144) (lf 1712265) (lf 1712265)) (node (lf 102816283967642) (lf 8265042159511796252716) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827035) (lf 1117019165116268646) (lf 1827035) (lf 1827035)) (node (lf 3424553) (lf 127558247759908) (lf 3424553) (lf 3424553))) (node (node (lf 88521223397525) (lf 1026920781068402742) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 8412616117599299239990) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 127555160989744) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 26940786663461) (lf 1117018062383415396) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 8265096210403906191418) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194347) (lf 7010429357724455305228) (lf 16175194347) (lf 16175194347)) (lf 105557411430407))) (node (node (node (lf 4630618117) (lf 837764092583575576) (lf 4630618117) (lf 4630618117)) (node (lf 1532083) (lf 1053965465221333032) (lf 1532083) (lf 1532083)) (node (lf 2040009) (lf 8486457146985404858440) (lf 2040009) (lf 2040009)) (node (lf 3326211) (lf 882790193923653658) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 1117012562409111576) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 8412670155297269645356) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 8634103163766457532500) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 1044949473899970598) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 900825489059938368) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 8486457137089800208438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 7231817306008113594376) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539301)) (node (node (lf 90067113590792198824411146) (lf 1035922479140667432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 9150593969139103825978) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 127552744357900) (lf 132507191877809) (lf 132507191877809)) (lf 1053936877918584843))) (node (node (node (lf 9740061028098481635332) (lf 1026920777309929496) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 8634103157169387765832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 1044928582776078368) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 102265050841128) (lf 14295408773) (lf 14295408773)) (node (lf 106115624272048) (lf 8634103141776224976940) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442787) (lf 9150612001129799385178) (lf 15772442787) (lf 15772442787)) (node (lf 3473729) (lf 1044957171152568368) (lf 3473729) (lf 3473729))) (node (node (lf 15101075617) (lf 1053952274437324872) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 8855473083357955145782) (lf 128106595147973) (lf 128106595147973)) (node (lf 129207851638955) (lf 6494019600652427411464) (lf 129207851638955) (lf 129207851638955)) (lf 3441009)) (node (node (lf 33538124898341) (lf 864793387331960872) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948557) (lf 8855337980866691924032) (lf 16174948557) (lf 16174948557)) (node (lf 1007715) (lf 828750302298767380) (lf 1007715) (lf 1007715)) (lf 116561923440647))) (node (node (node (lf 95118293049477) (lf 900825483422728216) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711688377) (lf 8633913990591875072044) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1026940575498928218) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 891803990382395428) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527668744) (lf 112161730035756) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161633475) (lf 8633913996089433210934) (lf 14161633475) (lf 14161633475)) (node (lf 129757741859012) (lf 9150621013826612281444) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244363) (lf 1044949476047454278) (lf 3244363) (lf 3244363))) (node (node (lf 55528088969221) (lf 1080980469271363668) (lf 55528088969221) (lf 55528088969221)) (node (lf 12175328513094792527882) (lf 8043681238323460374586) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 1044942874816839688) (lf 15906726061) (lf 15906726061)) (lf 3506553)) (node (node (lf 3288719403) (lf 1026926274868150312) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7010483406417541988374) (lf 7986798647) (lf 7986798647)) (lf 1053965465221333003)))) (node (node (node (node (lf 1335429) (lf 102258474024984) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333678120) (lf 981901273039798312) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1826967) (lf 9150666030031676768320) (lf 1826967) (lf 1826967)) (node (lf 16040845503) (lf 909828289865531414) (lf 16040845503) (lf 16040845503))) (node (node (lf 936845490254872712) (lf 128656551526424) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1423172670715281452) (lf 8855337969871575646252) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401457348688) (lf 8265123246295321624660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 1116992773615976502) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 9150485880549023481910) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071984270166769830) (lf 6124949611188743929864) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3318163)) (node (node (lf 1333091880732508196) (lf 1080992563899269226) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8117504253868195217548) (lf 8855392020763685584954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385)) (lf 100059182333963))) (node (node (node (lf 13221568645) (lf 954857684640038936) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 1053967664244621352) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8265123239698251857992) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 1044931880908357658) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 1080987063388209176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 8855473099850629562452) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 1044931881982099498) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 1008911880117026880) (lf 1318945) (lf 1318945)) (node (lf 13490512067) (lf 8265123229802647207990) (lf 13490512067) (lf 13490512067)) (node (lf 1117024664621449416) (lf 6493974564656153624584) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457383)) (node (node (lf 129204227498147) (lf 837769590141796392) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750412361) (lf 8634112156672061128762) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789224625) (lf 1044931879968833548) (lf 132506789224625) (lf 132506789224625)) (lf 1035930175722176523))) (node (node (node (lf 13422895236) (lf 1116992771199516696) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 8486322023603420708908) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 9150620998433449492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687))) (node (node (lf 30238650343447) (lf 116558702215208) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 8855473077860397006892) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 9150639022727563657306) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 936856486981271620) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 119860458913882) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 7379562422871689527354) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062978719843958954) (lf 8781415865796572561416) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539313)) (node (node (lf 90673421238059478307651620) (lf 981886979388424232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069898653896) (lf 1008918479602712640) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (lf 126457528238091))) (node (node (node (lf 918828892453707908) (lf 1026926274868150296) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638710399003) (lf 918839888643096620) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832803997) (lf 1117012568046501978) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 101166881308708) (lf 3178785) (lf 3178785))) (node (node (lf 10404224882845061103626) (lf 1026915283510263852) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55530236715075) (lf 918839889314185270) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219142) (lf 8855491124144743727206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 1071984268622544976) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 1035947771532460122) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 8633977048683239768122) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 1044949471886704648) (lf 15906676941) (lf 15906676941)) (lf 3375485)) (node (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8634058116775067467840) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 747680004066017302) (lf 206716307161204) (lf 206716307161204)) (lf 10469310488))))) (node (node (node (node (node (lf 286725) (lf 109961632350232) (lf 286725) (lf 286725)) (node (lf 7449600047) (lf 1053952271081603112) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509764628) (lf 8634085138372831739968) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007707) (lf 6272640665065582018582) (lf 1007707) (lf 1007707))) (node (node (lf 9961593105864873558022) (lf 112163608395800) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 105015911276715) (lf 8486367059599694495788) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 1117015866581385312) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 108863999754276) (lf 3195173) (lf 3195173))) (node (node (lf 120409073885339) (lf 837769596718497846) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953940559313576148996) (lf 8633941017687197483062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608643239) (lf 792721503602212896) (lf 128108608643239) (lf 128108608643239)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 1035951070067343456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491845314) (lf 1008918479200059450) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895)) (lf 3506557))) (node (node (node (lf 106663500726404) (lf 123151745089560) (lf 106663500726404) (lf 106663500726404)) (node (lf 131954281685164) (lf 1117009263874179112) (lf 131954281685164) (lf 131954281685164)) (node (lf 14966907031) (lf 1035940077903855688) (lf 14966907031) (lf 14966907031)) (node (lf 15973728446) (lf 1044946174291296278) (lf 15973728446) (lf 15973728446))) (node (node (lf 5570224147) (lf 1026937269984591896) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211759) (lf 1026932876770050092) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321377) (lf 9150566961834990714964) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489035404) (lf 981886983817871418) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 1035940076695896118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803303) (lf 6493920521460625080328) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 32438747504683) (lf 864785690750451752) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 8634058113476532584506) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510795824) (lf 6124994649384040972300) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 864785690750451723))) (node (node (node (lf 73735) (lf 1080958476085461016) (lf 73735) (lf 73735)) (node (lf 1507506) (lf 1080992560946429992) (lf 1507506) (lf 1507506)) (node (lf 52232909840411) (lf 9150566955237920948296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 101165807468576) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 1117018059967332376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 8855419034664868462636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 8412724223781565628506) (lf 15772459235) (lf 15772459235)) (node (lf 3326269) (lf 882806693846089776) (lf 3326269) (lf 3326269))) (node (node (lf 1297071879269629976) (lf 1116998271174115392) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1646665) (lf 8486511180285328752694) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 765686706262540296) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457387)) (node (node (lf 128655344107691) (lf 981884780365135912) (lf 128655344107691) (lf 128655344107691)) (node (lf 1513271052884099144) (lf 918844288031850560) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1085497268139327664) (lf 1044957168736649228) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1035933474257109003))) (node (node (node (lf 1155085) (lf 981886979388424216) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 7379535393577343860780) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510321755) (lf 1008922878454530132) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 1071957877122252832) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 128653330300968) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 7379535399074901999670) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 9150612004428334268512) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3227975) (lf 1071971072872398928) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 131955086819440) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 8412580091001303466042) (lf 15638077641) (lf 15638077641)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765)) (lf 3539315)) (node (node (lf 130304007577771) (lf 1080966172666970152) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107586579) (lf 1117004870659801152) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1044943975133790228) (lf 1728691) (lf 1728691)) (lf 981901273039798279)))) (node (node (node (node (lf 286731) (lf 125354795368472) (lf 286731) (lf 286731)) (node (lf 62126769446959) (lf 119860458373160) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 8634103152771341254720) (lf 14295802005) (lf 14295802005)) (node (lf 1007677) (lf 828755799991205910) (lf 1007677) (lf 1007677))) (node (node (lf 1712269) (lf 1053952271081603096) (lf 1712269) (lf 1712269)) (node (lf 104466155454634) (lf 918844286689673260) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321435) (lf 1117018065604640868) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 130854232637476) (lf 3309863) (lf 3309863))) (node (node (lf 119859250954395) (lf 954863187030343734) (lf 119859250954395) (lf 119859250954395)) (node (lf 117111747289283) (lf 7822320307239519846454) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 101166881873968) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)) (node (node (lf 126456052375714) (lf 1035953269090599012) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301381) (lf 1080976073238118458) (lf 121510062301381) (lf 121510062301381)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 2684551179))) (node (node (node (lf 4630585349) (lf 131948911853592) (lf 4630585349) (lf 4630585349)) (node (lf 3959840803) (lf 1117012562409111592) (lf 3959840803) (lf 3959840803)) (node (lf 2040021) (lf 8043735289215570313288) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 7231844337501482516506) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1117009263874179096) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 1117004869317623852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013431976714698912) (lf 8855446078252865290324) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 127555698212902) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 1053944577855930426) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8043735279319965663286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 828744803935240200) (lf 132506789388489) (lf 132506789388489)) (lf 3424613)) (node (node (lf 58827831877675) (lf 981879282806915112) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8486511182484352008250) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107185) (lf 1044917586317459468) (lf 132507192107185) (lf 132507192107185)) (lf 1026915279751708683))) (node (node (node (lf 1122313) (lf 112162400288792) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 8855446071655795523656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 10537312389) (lf 1117024657037197336) (lf 10537312389) (lf 10537312389)) (node (lf 106115691323553) (lf 8634085127377715462188) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 1044943977012838448) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 1008916278163537992) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 8634103147273783115830) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 6272640657369000624136) (lf 131407411962059) (lf 131407411962059)) (lf 3342703)) (node (node (lf 26941055131685) (lf 1053942375476805672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432137) (lf 8412616123096857378880) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947)) (lf 1026930672914726923))) (node (node (node (lf 11611119757) (lf 1053944574500093976) (lf 11611119757) (lf 11611119757)) (node (lf 12953526455) (lf 8264979109117012951084) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 1080980472492589140) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 1044943975939096608) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 837764099160358956) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 8264979114614571089974) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 8855491120846208843872) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408201) (lf 8191291225207982391364) (lf 3408201) (lf 3408201))) (node (node (lf 55528357404707) (lf 1026937273742819412) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979639883) (lf 9150449853951027707962) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 127555697967112) (lf 16175177963) (lf 16175177963)) (lf 3424633)) (node (node (lf 1062946280693907596) (lf 954868679756480552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 8486457142587358347328) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 1044919786011836438) (lf 958549) (lf 958549)) (lf 1026943867054456839)))) (node (node (node (node (lf 548899) (lf 136349911810072) (lf 548899) (lf 548899)) (node (lf 62126769446953) (lf 128656551526440) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 9150620994035402981440) (lf 1728711) (lf 1728711)) (node (lf 14020074998952721350716) (lf 855785094336987158) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1450145) (lf 123158993305624) (lf 1450145) (lf 1450145)) (node (lf 4362575931) (lf 8412616112101741101100) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 1080992567120494698) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 130857453862948) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 1035927980323160118) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 8486403093894271664182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999238) (lf 15570763893) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3490139)) (node (node (lf 22542605918217) (lf 1053968767111741542) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 8412670162993851039802) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343)) (lf 105557411430411))) (node (node (node (lf 4630683653) (lf 864785690750451736) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 1080987063388209192) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 8634031099575349706824) (lf 15101239497) (lf 15101239497)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1026943867054456856) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 8486457131592242069548) (lf 12819325111) (lf 12819325111)) (node (lf 6778806339) (lf 8855464092651374805076) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 1044957170481479718) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 112163072213056) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 8634031089679745056822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 1044919785072312328) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359079)) (node (node (lf 90068884478223274941366282) (lf 1053936877918584872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8634103149472806371386) (lf 7449731143) (lf 7449731143)) (node (lf 132507057856721) (lf 828753600296828940) (lf 132507057856721) (lf 132507057856721)) (lf 900819985864507399))) (node (node (node (lf 9740205143286557491204) (lf 1035927976698888216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512780695877238806) (lf 8043600165833586163756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 8855464086054305038408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 828759099197227040) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 105563585773608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272032) (lf 8855464070661142249516) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 8634112174264247173210) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506497) (lf 1071984266475061296) (lf 3506497) (lf 3506497))) (node (node (lf 123158188531868) (lf 1080973872201597000) (lf 123158188531868) (lf 123158188531868)) (node (lf 128107132035271) (lf 9150620988537844842550) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458690250) (lf 828755799051681800) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393)) (node (node (lf 24741897609229) (lf 900822184887795752) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 9150485886046581620800) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007699) (lf 7231844334202947633172) (lf 1007699) (lf 1007699)) (lf 116561923440651))) (node (node (node (lf 112710479093893) (lf 112163071459352) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261814) (lf 8855274919476792344620) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1035947774753685594) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 127554489204772) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 954857689472204844) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 8855274924974350483510) (lf 15235375299) (lf 15235375299)) (node (lf 129757943210180) (lf 8855491123045232099428) (lf 129757943210180) (lf 129757943210180)) (node (lf 3342667) (lf 1044957172628963398) (lf 3342667) (lf 3342667))) (node (node (lf 55528357404677) (lf 1117009266290393172) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175328519692063694858) (lf 8265042167208377647162) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177957) (lf 1044943974328483848) (lf 16175177957) (lf 16175177957)) (lf 3539321)) (node (node (lf 3288719399) (lf 1035933474257109032) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 8265123235300205346880) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 7231844335302459260950) (lf 2039929) (lf 2039929)) (lf 1035953265466703883)))) (node (node (node (node (lf 1597573) (lf 105557411561496) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 1008922871206674472) (lf 12953460909) (lf 12953460909)) (node (lf 1630359) (lf 954875284611039304) (lf 1630359) (lf 1630359)) (node (lf 1949918) (lf 127555698081814) (lf 1949918) (lf 1949918))) (node (node (lf 1204243) (lf 131955086458904) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 8412697198885266473044) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 864793393506025530) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 954875283403079734) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342687)) (node (node (lf 1333088032240467976) (lf 1117021360918298730) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707800064226900869260) (lf 9150539925943575281722) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 8191020978444014092300) (lf 62129856716849) (lf 62129856716849)) (lf 109955994943499))) (node (node (node (lf 10000375941) (lf 981879282806915096) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1080989262411497512) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 8412697192288196706376) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 1044942876024799258) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1117015860944044056) (lf 1220629) (lf 1220629)) (node (lf 35738221944865) (lf 8265123224305089069100) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913024035) (lf 9150621005030519259220) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 936849888971980842) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749209) (lf 1026926278626541632) (lf 35736342749209) (lf 35736342749209)) (node (lf 127007083520195) (lf 8412697182392592056374) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 828750301493461000) (lf 1925227) (lf 1925227)) (lf 3539303)) (node (node (lf 129205167038635) (lf 864791188308672552) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 9150620990736868098106) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587536) (lf 891813890684928012) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 900825483422728199))) (node (node (node (lf 106507) (lf 864793387331960856) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 8633895976193365557292) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 8855491107652069310536) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 119857237147688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 8855491092258906521644) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 9150666044325327929434) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227973) (lf 127556503666756) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 123158993797216) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 918839889582620730) (lf 14027399365) (lf 14027399365)) (node (lf 1071985919098699946) (lf 828759097586614280) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359091)) (node (node (lf 90673421238059478307651596) (lf 1008908577555300392) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1026932878112227392) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1044926382947483668) (lf 679987) (lf 679987)) (lf 128656551526411))) (node (node (node (lf 253963) (lf 1035933474257109016) (lf 253963) (lf 253963)) (node (lf 34638576050203) (lf 7822284272944942678060) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1026943874033811552) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 855780690384781348) (lf 3211553) (lf 3211553))) (node (node (lf 10404368998033136959498) (lf 1035922482765021228) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021443) (lf 7822284278442500816950) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 9150639029324633423974) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673)) (node (node (lf 56628540153895) (lf 1053962170041974874) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860459299010) (lf 8855337977568157040698) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906676909) (lf 8781587002582412951560) (lf 15906676909) (lf 15906676909)) (lf 3391869)) (node (node (lf 4228243499) (lf 112163608395816) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 8855419045659984740416) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924212) (lf 765694402843934742) (lf 25233924212) (lf 25233924212)) (lf 94568469331992))))) (node (node (node (node (node (lf 548869) (lf 13691486232) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 1080973869248479272) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8855446067257749012544) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 828753600967917590) (lf 1007675) (lf 1007675))) (node (node (lf 1155209) (lf 954873077803057176) (lf 1155209) (lf 1155209)) (node (lf 105015911276699) (lf 8633941012189639344172) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 1035953272311824484) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 111063023042596) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 864791194482769974) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 8855301946572114755638) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 792724801734443046) (lf 131407277777095) (lf 131407277777095)) (lf 3473749)) (node (node (lf 127005875298467) (lf 1053965468576858208) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301387) (lf 1026932877709574202) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856929871) (lf 5903624713299868942348) (lf 62129856929871) (lf 62129856929871)) (lf 3539325))) (node (node (node (lf 1089541) (lf 125351036780568) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1008926169741606952) (lf 1466419) (lf 1466419)) (node (lf 122059885166742) (lf 1053954476413370440) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162371) (lf 1044949472826228758) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 1035944469373550616) (lf 5570256915) (lf 5570256915)) (node (lf 35738356211743) (lf 1035940076024807468) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305041) (lf 8412724220483030745172) (lf 15101305041) (lf 15101305041)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 1008908581582143546) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 1053954475205410870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404873) (lf 828743704423596040) (lf 132506789404873) (lf 132506789404873)) (lf 3514795)) (node (node (lf 58827026571307) (lf 900814488306286632) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 8855419042361449857082) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 6272568601973985820684) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112161729118215))) (node (node (node (lf 188423) (lf 1116987273641295896) (lf 188423) (lf 188423)) (node (lf 12349489300) (lf 1117021358502264872) (lf 12349489300) (lf 12349489300)) (node (lf 104576584825608357357961290) (lf 8412724213885960978504) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 891800691847495712) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 1117019159478976536) (lf 10537312403) (lf 10537312403)) (node (lf 1441187618913386528) (lf 9150566939844758159404) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789635) (lf 8486511200076538052698) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 891813893100847152) (lf 3244351) (lf 3244351))) (node (node (lf 1297089471455674392) (lf 112163609083976) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 44535120453701) (lf 8634085132875273601078) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 792708304429416456) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539307)) (node (node (lf 1053944578930204834) (lf 1008906378532012072) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396716473473078771784) (lf 7822320312737077985344) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974965) (lf 1071984264059142156) (lf 974965) (lf 974965)) (lf 112163608395783))) (node (node (node (lf 1206988890263601156) (lf 1008908577555300376) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 855785096552530070) (lf 918836590108164140) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6241869909) (lf 1026937276964044884) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7453367399271520305184) (lf 3227927) (lf 3227927))) (node (node (lf 12215050386) (lf 131951865233448) (lf 12215050386) (lf 12215050386)) (node (lf 13624713411) (lf 918836590779252790) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 8634112177562782056544) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 1044942878440718398) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 136353133330552) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 8486367067296275890234) (lf 15638012041) (lf 15638012041)) (node (lf 7584194661) (lf 891813890416492552) (lf 7584194661) (lf 7584194661)) (lf 3252619)) (node (node (lf 130304007577741) (lf 1116994970222805032) (lf 130304007577741) (lf 130304007577741)) (node (lf 12470404363979179180050) (lf 8043735284817523802176) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 15168323762) (lf 1044949472692011028) (lf 15168323762) (lf 15168323762)) (lf 981901273039798283)))) (node (node (node (node (lf 548875) (lf 126454307012632) (lf 548875) (lf 548875)) (node (lf 35737416605737) (lf 123158993305640) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 8855464081656258527296) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 7453277321781414592534) (lf 893021) (lf 893021))) (node (node (lf 1319049) (lf 1080973869248479256) (lf 1319049) (lf 1319049)) (node (lf 104466155454618) (lf 7822320301741961707564) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321435) (lf 1053968770332967014) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 127556502716452) (lf 3326247) (lf 3326247))) (node (node (lf 981886983818403986) (lf 981884784794615862) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311491) (lf 8043681236124437119030) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 101166881923120) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)) (node (node (lf 15436529831) (lf 1053967667600113764) (lf 15436529831) (lf 15436529831)) (node (lf 130306155323589) (lf 1117004870257147962) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100059182202887))) (node (node (node (lf 1409392645) (lf 136347495235608) (lf 1409392645) (lf 1409392645)) (node (lf 3959840787) (lf 1026943867054456872) (lf 3959840787) (lf 3959840787)) (node (lf 1843401) (lf 8265096218100487585864) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 8191075029336124031002) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 1026940568519524376) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 8043735273822407524396) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 9150593983432754987092) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 1080966175620202554) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 8265096208204882935862) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835899593) (lf 7305586267904576503816) (lf 136904835899593) (lf 136904835899593)) (lf 3457381)) (node (node (lf 58827831894059) (lf 1008900880973791272) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 8634085135074296856634) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074449) (lf 6272586616372495335436) (lf 132507192074449) (lf 132507192074449)) (lf 1035922479140667403))) (node (node (node (lf 22541666164741) (lf 954863182198259736) (lf 22541666164741) (lf 22541666164741)) (node (lf 34638307581975) (lf 7379517379178834346028) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 9150593976835685220424) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 1044926383752790048) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 94568469332008) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288670369) (lf 8855446056262632734764) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 8634103167064992415834) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1044946176036126768) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 1026930676673052744) (lf 15100813469) (lf 15100813469)) (node (lf 1477224663142137864) (lf 8855464076158700388406) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411962027) (lf 828753600028393480) (lf 131407411962027) (lf 131407411962027)) (lf 3375473)) (node (node (lf 33538393350187) (lf 1080963973643681832) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353741) (lf 8486403099391829803072) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 1044917586854330388) (lf 974931) (lf 974931)) (lf 1080973869248479239))) (node (node (node (lf 13758603405) (lf 1080966172666970136) (lf 13758603405) (lf 13758603405)) (node (lf 16711622839) (lf 8412553061706957799468) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1117009269511618644) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 1044949473497317408) (lf 3490073) (lf 3490073))) (node (node (lf 18143619751945) (lf 864785696924631084) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 8412553067204515938358) (lf 14161600707) (lf 14161600707)) (node (lf 129757943210210) (lf 9150639026026098540640) (lf 129757943210210) (lf 129757943210210)) (node (lf 3162443) (lf 1044949475913236548) (lf 3162443) (lf 3162443))) (node (node (lf 24741763391493) (lf 1035944472997576788) (lf 24741763391493) (lf 24741763391493)) (node (lf 58829979607107) (lf 918844287629197370) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 1071957875511640072) (lf 15906726117) (lf 15906726117)) (lf 3449251)) (node (node (lf 129753983303820) (lf 981890277923356712) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916691) (lf 8634031095177303195712) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495)) (lf 1026943867054456843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215908654132681343016) (lf 131955086458920) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728663) (lf 8855491103254022799424) (lf 1728663) (lf 1728663)) (node (lf 1941725) (lf 882806692101259286) (lf 1941725) (lf 1941725))) (node (node (lf 1712289) (lf 125358016593944) (lf 1712289) (lf 1712289)) (node (lf 4094124077) (lf 8486403088396713525292) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 1117021364139524202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 828755801064947750) (lf 3522857) (lf 3522857))) (node (node (lf 121506572230805) (lf 1053942378832674870) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377215173) (lf 8633977046484216512566) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 5460866824533992112136) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3162463)) (node (node (lf 26940786663433) (lf 1080990364876013670) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8486457139288823463994) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943847) (lf 7305577262904345001996) (lf 16040943847) (lf 16040943847)) (lf 125354795368459))) (node (node (node (lf 4630814725) (lf 900814488306286616) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 1117015860944044072) (lf 1466515) (lf 1466515)) (node (lf 16711852233) (lf 8855392028460266979400) (lf 16711852233) (lf 16711852233)) (node (lf 3482023) (lf 7231871359099246788634) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1035951066443415576) (lf 12013756563) (lf 12013756563)) (node (lf 105565935583414) (lf 8634031084182186917932) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778806307) (lf 9150611997831264501844) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 1071984265803972646) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 954868684588482624) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 8855392018564662329398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117020816129425608) (lf 720650709586149384) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408231)) (node (node (lf 90068884532267569981440010) (lf 1080958476085461032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 8855464078357723643962) (lf 7449862223) (lf 7449862223)) (node (lf 132507057856689) (lf 1044928581433901068) (lf 132507057856689) (lf 132507057856689)) (lf 954863182198259719))) (node (node (node (lf 9740205152082650513412) (lf 1053942375476805656) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 9150611991234194735176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7305703374689027883040) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 109961632350248) (lf 1237015) (lf 1237015)) (node (lf 106115624206496) (lf 9150611975841031946284) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 8855473103149164445786) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 909831590682116158) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 1117002669220626504) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 8855491097756464660534) (lf 15638012103) (lf 15638012103)) (node (lf 1071986469458690218) (lf 7674611221371986198536) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023)) (node (node (lf 33538393350181) (lf 112162668757032) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948553) (lf 954875284074168384) (lf 16174948553) (lf 16174948553)) (node (lf 1007667) (lf 1044923084412551188) (lf 1007667) (lf 1007667)) (lf 125358016593927))) (node (node (node (lf 112711552835717) (lf 954868679756480536) (lf 112711552835717) (lf 112711552835717)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1053962173263200346) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 101166478606372) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 981879287236476972) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 9150422830154240180278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 9150639028225121796196) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 1044949476315889738) (lf 3178833) (lf 3178833))) (node (node (lf 10773096719422698307588) (lf 1008926173768187994) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410282221763) (lf 8412616119798322495546) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 7674755336560062316552) (lf 16175177933) (lf 16175177933)) (lf 3187075)) (node (node (lf 4228259887) (lf 1053947873035026472) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 8412697187890150195264) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 8191075027137100775446) (lf 206716307161204) (lf 206716307161204)) (lf 1053968763756265483)))) (node (node (node (node (lf 1335443) (lf 109955994943512) (lf 1335443) (lf 1335443)) (node (lf 132504104607917) (lf 1026937269984591912) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967005383) (lf 981896882375311432) (lf 14967005383) (lf 14967005383)) (node (lf 1949886) (lf 1071957876451164182) (lf 1949886) (lf 1949886))) (node (node (lf 1543675923) (lf 136353133035544) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 954875282731991084) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 8486484175180238897236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375405) (lf 1044931881713664038) (lf 3375405) (lf 3375405))) (node (node (lf 990879889489084564) (lf 900822190525055034) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 981896881167351862) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404901) (lf 6493884492663606050824) (lf 132506789404901) (lf 132506789404901)) (lf 3408225)) (node (node (lf 1333091880732508168) (lf 1117024659453182064) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898132620) (lf 8265123232001670463546) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722499121) (lf 1044916486805815308) (lf 62129722499121) (lf 62129722499121)) (lf 126450682626059))) (node (node (node (lf 13221601413) (lf 1008900880973791256) (lf 13221601413) (lf 13221601413)) (node (lf 12550824099) (lf 1117018059967332392) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278171) (lf 8486484168583169130568) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178761) (lf 1044949473094664218) (lf 3178761) (lf 3178761))) (node (node (lf 46730922074131) (lf 1035953265466703896) (lf 46730922074131) (lf 46730922074131)) (node (lf 1441187619047702576) (lf 8412697176895033917484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181459523) (lf 8855491114249139077204) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 1044942877098541098) (lf 3440955) (lf 3440955))) (node (node (lf 53328528793625) (lf 1035933477881299008) (lf 53328528793625) (lf 53328528793625)) (node (lf 15503794375) (lf 8855419040162426601526) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 7231844327605877866504) (lf 61030076801099) (lf 61030076801099)) (lf 3359083)) (node (node (lf 129205167022243) (lf 900819985864507432) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192783) (lf 8855491099955487916090) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 936849886958714892) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 900825483422728203))) (node (node (node (lf 221195) (lf 900822184887795736) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 8855256905078282829868) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 9150639012831959007304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))) (node (node (lf 10256524826167014998022) (lf 123155772080168) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 9150638997438796218412) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426148) (lf 8486529217773582450784) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293509) (lf 936857586492899398) (lf 3293509) (lf 3293509))) (node (node (lf 11476983971) (lf 125358017052772) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 7822284280641524072506) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 7674638242969750470664) (lf 1941613) (lf 1941613)) (lf 3391859)) (node (node (lf 90673421238057828838834188) (lf 1026922976333217832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 1035940077366984768) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1044931880505704468) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 131955086458891))) (node (node (node (lf 385055) (lf 1053947873035026456) (lf 385055) (lf 385055)) (node (lf 94905178124558541550665770) (lf 8043645201829859950636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265136760400524181660) (lf 1035951073288568928) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244321) (lf 891809487940616228) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 1053936881274535980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 8265006136212335362102) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 9150666053121420951658) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342675)) (node (node (lf 56628540203047) (lf 1080983767806247002) (lf 56628540203047) (lf 56628540203047)) (node (lf 128656552321218) (lf 9150485882748046737466) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906480301) (lf 1044957168468213768) (lf 15906480301) (lf 15906480301)) (lf 3416479)) (node (node (lf 7449468971) (lf 954873077803057192) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 9150566950839874437184) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 792716001010810902) (lf 16712016057) (lf 16712016057)) (lf 100066027552792))))))
set_option maxRecDepth 524288 in
private def p33062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea0c0c049030106d603081b481fb017c07e40ff80be03fa19ac04b06690cce025833280cf0174033437380c60dca198c04b06610ce60258338866f012c19b4185809206120c1c0490305038e02380e281bf011c06f40e1808e038206ec04701b90dc6031837086eb018c1ba406980ba01a2202c5ed0809100e2f68402836f01840db427f8c0e09fa225c6050895112630284488e97181478842838c0e0a0a140c607050110062f684008e8b0a6477f44e58bd6139226ec5eb09b9137e2f584de8e731dbc3b0472d8ede1ce235bc76f0d6d1a4e3b786928e4f1dbc39646ef8efe1d92350c77f0d4118b63b3862c8cc71d9c33146558eee1952313c7770c4d1b663bb86ee8daf1b6436b46c38db21b0a353c6d90d4d1a5e36c86968e4b1c9c39247158e4e1c52384c7270e111cfe3ab87448e771d5c39d472f8eae1cba319c7890c651cd63c4873e8d971e2439a43e78d960f9a3a4c6cb0e991c76365871c8dfb1b2c37e471b8e361d2a340c7490d0118ae3bc862a8d0b1de434246158f0e18523bdc7850c291d963be86148ec71dec30a475d8f06185237fc7810c29177e3b285de8d8b1d8c2ef46338eba177a1f3c6ff07cd0a6e362829a802f18cc00b462d8c5a005a315c62b002d189e3138016828b01140a24fe58b260ac40e44f8f8146011c7c74145828a014a7f1c4d100491a963ab86a49fc315ec30c4f978afe07aa364c1f70576085a34dcf970d350ab636482ac9eef0fc423046898ae607b213ec201026209f47bb82ad0d121d9c3634e1b9d4e093c70d4fdf826a19aa37ac6cb0de93f7632586718eee19c232dc05d03b200c40334631813e03a406e40858cb60212035c63100d50f162ce83c49fb71b8431f4fd98dc61bc63bc86f09faf0d341e14fd5849e19aa7e9c02900d53f461d2804505c60d2c19946598cb202127e7c6f70789196632c864300ad197e32f80849f9b103421c4fcb808a03b406f4fc1892e3f027e4c6430df53ede0768fb68cab19540424f799ef2060a364c6c901091d7e3bf875f0bbd3f1e02281950056014a7e2c6430d593e66076819703ea19aa7bfc2bb04351a3624b83c68cd70114335871b0d1a060400880051efd19ae02286470cd63e62364c65b0e921b227c2c0851f0a052a7c5c017010a3e2c315469d8e361a7236ec7670db93f0e0548faa8dd71b2c37546318c62021232bc65701093cc60428f3107853f0604283c71e633cc432a4fbf9f660b1a0a2cfa702893ef6022806700aa3eee321864e836701840d94fb98532083c16346bd8efe1af27dbc0450252051406e86670cfd3ed637e86cb0ca53ece3b686d08bf317e47d8c6150ed61dfc3be46958eae1a522fdc5e907be119c2fd46398c721c22387c77f0e1d3ebe10a82be8edb1dbc3b6465d8cba0212381c77f0e051aee15f863d8c7a1aea7d6c08905b13eae12e80e68d331ddc34c4fa98ece1a227d3c67f0c871d9c3214fa581da05127cac047010a3e540714fa38f121aea326c7790c991aa635482189e47177c30a8f230eb93e863bc869a9f27054416c4687824e021403486318caa1ddc32546298d0e1a3431486310c7e1ba47c94f9f8cb202127c9cf9300ad3e7604283330cb21b963b386e49f370b8c19c4f9980a6000c06e4f978ef21aaa333c7670ccd3e5633387670cb11ac631886b09f27001c19946658eee19927c1c0471f053e46023802b01da3dd602980851eea18fa33bc7490ced19f633e86869f1f04bc06e4f8d8eee1a1a339c7790ce51b863bb86e09f171de432b4f898cf6051a7c3c145010a3e167ba867a9f07028c317c0850cb218bc33380de9f0302a407346698cd21d243454f7f81ba014c7bec6650cfb1ddc31f46618cfa1de43304f7b8c621a323a0c77f0e813de634680850c6219727bbc15d03011aa604286a91eeb1ddc32a47558b4618de31b87549ee70d2c27d4f718b2a187a35cc3c11e8918ee31d86b89edf05840b185e69e9311f47a44f6d82f209422fdc4030e1217ec31cc6390ee53dae2f785f69eab3d5435d46358eda18d436882be9ed3081c15f4f5f8462091a24fc615093e3d7c3be46cd8e4a18e436a82c08c7b18f43664f6782fa392a7b2c21515a93d8e36686b38f121aca7b0c5310b793d7e3bf871e9ebb0d0417b4f5b88de18627acc17d04a11d863b085de9eaf0f4c2e047058ede1c12337c6390cdd1c363c4870c9eab1e243b44f538bbe1c443b7876085230a3c148823f03853d462f38f4f803e008426a4f4d88fa01bc0a781209e97059c0e14f49829a3d1e037812087cb0f7c1f28303002e1b6c3bb86269e8b17dc24d87218eda1dbc3904f43803200841934f4185620a3a79fc2ed06f93cf63a486689e770d0c28185e69e7308cc1224f378c2a1cb43b787808e2f1ddc38b4f3588ea0e8a799c57f0c313cc63bb86f686a30d44797c2e506853cb62f282449e57185415f877d0efe1b3a794c57f1e4f11f430c4f25888e18543868f238f121dea790c54b03893c7e0af81c09e3b17a42fc84df1e371dac395c77f0e553c660ed8f178c2a1a943ab87829e2b15fc789c4750c313c4623284489e1f02e40854f0d8bc2062428c45fd8bd217f2785c5e90be217ea784c943052a24ba783cbf105322ae2782c569042616a2781c60704520a7c14a827e9e03057c0c84eff842615a40ed4efd82fa066a2fbc5e90bed) (ReplayFast.packedGroup 6 0x353c75183491d4945463998697033544e689c8600a29f3a5c75385411d5d453626f914b8e4e1d4a8a4c17d1d59451e2948600a28b3a5c6da81d51ce1450e29184eca28317cc25c8f22a27f13bc2f18244a27b05c4272513b817a100a89cc4330a6944de25885eb1e453fb60938feca26b17941235133a15a127288dc297223544c62c18622a25f1c24200512d8aea1862895c47d073d44a625884faa24f1bbc892c76b0bf9448e26585970ab9448686a911f8b06447614e861ea237181c88751198ea2168c88bc5830c3d44562be81eea227084475d51118be2443e2f485f8a21b17c42fd510b835a1512884c5cf0805441e14e9002a20b0f7c20151038c2e0482880c481089143fe28085e6a1fb1d7431b85a0a1f715cc30c46c18e7e1b023aac7550eb943e63ae872f09b943de39f8544a0a7414c2a250d58c0e0a5c86a45a58eba18dc2d250f58bc60922879c4b309bd43c630390d4a1df0afc36890ed8eda17f2875c29d0c4143a631d8774a1cf18e420150e58c6e1d7282ed05d0dfd438e83e8400a1c3164c2e050df8bd217dc3b590dd8e561bbc2e984dea1b70fc42498460a1b3057c0c550d79efa037286ac565035a1d8c7d1827ea1a705940b385e6a1a3179c0b38292a19f01840f9865c85d30ba41f4832d0a460c9a803c2e5200d43361bf838508de423a865c063075e1952864c19502b205da863c289021143162b39094a18712cc78e50c189ca42fe78d85f6a17b0a64160506587e24192271c4b309c53ec678582991f6142ee14c82131e5542e62d190b78c6e1dc2815d02b066142d62ae857106f942ce04b80891b350bc620c82f10c3a14341a150b18596093411982b68db3144c0c840fb825e028c07d4009876215040ff80690c961a6436c837306ea002400a903901ee06da857cfbb00cd42b6392877aa15702dc14390a989260442853c0b7022118be023862ea14b13342f350a3843a3e5a34dc1f3042e1a6c0d950a18b3a086a84fc289056d427614481c0a13710a42178326a13311f403c8124a12f1cbc84ac4b109bd424e365872888e711cc30c50918a561802847c3f108b542360558108a11709bc133508984e60b62843c56d0c3142161768342a1071c9c3a1432f8aea1712192c325003a0cba840c75d0c6e16a23ccc52b0f3141fe2f184f2a0fb1c243bd47af8ac61eba7cdc1051f3541ee381872b09ba1764200507987d6104283bc52d09d941d61198248a0e71d7439f8546a0e30c74279506f837a0a4a836c4c50aa941ae237837b08b141a62389064a0cf1c7c24d5065820a116a831c7210bed41862648024a0bf1c243b985f6a0bb1c14201505b8ed617da82cc5cf0bed415e0a184a0a0ab13242638024a0a71cd43b150518806100405e82f9024a0e8c09d83b90941413e1f58458a09b11d47bf444b88ce112a825c14f07b212b27d9cfb3058141263b68f0aa08f0344124504584260772821c56f0c311fe62af86188fef06f42ab47f588c618623edc6150b9617da3ccc4c509dd077e0ef87990c311f16119828c8f331e6423e87da8f77087c2e041df83be1fe42bb87da83bf157c0ef87db0ae215ec3fb87f50f5f018c030903a83bf166c0ef873f0fb6157c2bf85710af61ebc3fb87f50c0617ac3ae829705321eec3e282b10f3f166430f41df8abe018c02e80610c261f6c2bf85710af61ebc3fb87f50966151c3a386a703be05c43cf50418bee40fe3b68742a07b1db42fb503b8966151a225c3df08951ba602486e90dca3dec7cf800d030540e603183b10ca940de237845e8d8b13f439d86c4a06b1934371503386663f6c02b4631805e011c03386310cca192a818c4cb0aa940be019806aa05b11dc092502b9fb60152814c3f108b1409e0588108a04b15fc1d04f0f88a63c3a811c0b704660422810c3f108d6123422c501f8156044c084501d8066019a7f4c56f1fd1406e20d8620a0330d943bc4fe389a63f8a80bc50d0bcd405623d8618a0270bc417785e6a0231bac1984ed788ea0e6270dce1b1dad403e1758326a01b1ce43888446a0170f7c223467d82b23f1c33e8180a01308c4122500786a60d0a802c3a90ca9400e2488620a00315c42ad4f639ec60afa7ffc5711e4d3ff626284ec9ff715b42c985588b7316e430c4ff988f218627fbc5770c313fd62bb8f269fe7035405682449fe30b741984fef85d60caa7f6c02902893fae13185e69fd313142ad4fe79f920f0a7d3cfa7028d3f4e1b0805a86c70d8c02d45b58b6a18627e7c02306513f2e32a865f0c7e1bac02b800706613e2632a8f889f7b19547e74f9b84660a4a7ccc64300ad3de67bc80e68f0309743c04f9185ba0cca7c7c6f707853dfe2b886189ef302cc1234f118af63c9a331c27705720ada061c0670c9e198c0614eff8c76177a3c4c6150dae0b02175c2eb05d2179a3c3c1330ca91e160298f7d1f1d1e0e2ff82748f033eac0598293056d1dfe248861c8efb1a2c79e80e28ef317fc29c406b80ba01aa1f2c0491ef10f8e1f183e48c53012c314477782523e4213ec04904f91a361d4868c8edf07dc7bf4767875e3e6a3b2c05d1f7918c609486308ec304a47e5475782523e623a6c05d1fa5015e022805680a701140294055808a015202cc04500b1151e30185468a8b180c2a245438c06150a223c605088d13862f584e089c717ac27140fb80be)) (q (ReplayFast.packedGroup 6 0xf7c8714f1d82e23c72970c2990bf14b7e14c877aa5bb119c2348c70a57b4af4398426584e2099296dc46912214b663658768a5af12c42f78f1ca5ab1dac7b5506189ea13bc19090609ed30a747b450ad828642b2969c6d71f71438e2f690e2a5a3149430043cb8796149c2de4f6187963d82967c5eb0bf14b362c18542a4cf11c493352cb8a5616f2962c56325894b2610383b90b894b1e644856b15514b162b28aa492bb2564234895ca587081c0f552c183260afa95fc56319194af63848404a5770bd426a4623853a188a95cc4c30a3e13ba95bc3f9020e116a95ac2b50c4141f683e8404a5670bb41bf52b187be4a4a957c6030966158c956cf3709bd460630184b30ac64602831d06309394aae3a1872722e54aa614f8fb28dab1b5416352a78ace449a952d0510bf94a8e1e085a0a5430c4c8e9529f87e6009294ecfbf0bed40ee2b1903aa5370ee48e9529985ea0e12828c47d0ed61dcc381872520a14a5e11085c0a52b0ee42d052938c0612e42f791e6a2c307240118384a08317bc8209160a2870c4c8a152918162042a947c72509414a361588620a51746741c250f98962159c87c52898e824a1e3a885a0a50b0094120928387ea179a940c3f501ca109a93fd07b0ed5417e82f8404a4fb2ec48628bac8e43128439085fca4f70c4c2794fb39f663c2a93cc6bd1e0549de84184dea4eb158467c52738bd641ca938c15f039141ce3018563096641ca937ccff0ace33da8c8c47723210c0e16f83029dd70ee4775522b8ae648aa8d0c133234145d62b19174a2cb11bc8b250c9805643223b3c04b0ecd1d96014876488bb11c422e525782c2495a919c3a52465474e23e91d289c7158c27151618ac24582832c47120c949b605880e68f3315d43cc506d8ade41b2935c50524513d2e2a78f4aa4d30e041bf83eb05ce1042314c4f90c511176082845ca4cf041422d85e50525499610382d6a4c705448b852618a42106428a4f179e2e077292fc2b30c3d49763a885a2a4b705c42b59094a4b305c42b5819d212a1cac348525784ae063292ac65524a7003c19852518ace1372927c4c50ade13ba85ad0b50aad49362d490b70bf9492e119828ea0670b7419a46c9839a1b22314d0330c514926249908ea48f248c14a8936a48b490c92285671911491664a92438ac2158c6455241956e15a465f4eeb86963baa91fc2ff13f913962b384e52297452c2d144538172114a334c66901c148f60ac8201030148ee30b81bb03dd48e61d5806aa46f179c1759235899e0092919c2df06e148c628383429cff057c0e14df19be2065c73f522f81623eaa916c47723d548ae0de81eaa4531784913cf6f0315489602f80a3025e3e2a8d4c4f92351488e23e8124a44308c4124521f88f2104290ec57b1e25486e23383df080142b685684a0a43311540855217825218ba867c1b30d3a433a90ac24d213d1b5639286d4a42704a404f80dea42304dc06f520f859641d415b520d8596400a905c21305320b1a775ceeb069a3bca904c46f073d39fe0ca8e7e9fbb00d47ee52078872481623c920387d21042253c4a70c31480612787569f4f03b47d38052a3ff11dc21c51fd8ee217f28fdc3dd0bcd47e625385b4a3ef06b478151f58c7217f28f9c5e5084d47c632a862f0c7e000c02951ef82ba0f9233ec1950cf91aae34286aaa3db3ea40c14eed88ce4412734ceed095639a28f5c5790c3147a60ca8e88a3cf17dc8f2c6330ed1478e37386e51e7a3e7c00580dea3c312cc2b184dea3bf130c27751c5a38a35428eec53b0a72130c279468780be1a1a8edc4b109b93f561008fd4a3b33fe421c4145825205128ebce1701da397276dc3491db5475633280dca3a715fc03c83a2a3a30b8c1b84f83825e3e0a8e7ced91acd4736234849ca06700540029032a27b15ac89e50978ad605c484b51cb843e0b6206cc0db01b23e2a76cc34b069a3b628e4c63f0dc20cc28e3c2710c0135fe1a58d7e9d3b09cc3004e738afa18620bfcfc70c7e05fc32a4df19ce6066474e4dd381d234b26e5cdd301da03bc6e54dd39ba603ac6f8477d8efa06128e2c1931ac1470e07680ef1b9d373607680ef1b9947061c68618a37f0ac416b51bd88e2186273dc197032a39ea8ddc015067146e62f690d4a36f15f48dad07f048946ce2be84f4a363130c28c5067a2d2419a8d7c6450dce0d2c198800700a946b60fa83e48c5318a40c151a58bc217940b44fdd826611140348fdd234946ae0ac91a98406060a7ccc3c31f321bea7e9c03b1fa50c0e1d283710606469e36e86f2a34b028407e445388a60442854c2b12151468e7b78188a343111407f519f85960a328cec3f305ea179a8cdc13501c546660a191979f6617f28cac4030e0a1b428c9c15307a212b28c8c121205a02ac088518f9fd6109a8c6c54d23170bd41bf518987e2461e2e885cd08b6116407a836b05021b042a1518587a2460e0a79170a3031d7439f8542a2ff1cfc389517d896612e4643517b8b2a18728bcc3e90bcd45de01c805aa2eb0bfc8b9c4b309b945c623b84aca2df0acc310516d87e211648b5d085084d45a62b3846922cf0bfc83d516586f60e828a1c4c32285458e11b80cb049145862c284b90a85457e2bf807903d94576185831b0049456e2b5829902e2083c0f05159807e01ea8abc0bd0495455629a8600a2a7) (ReplayFast.packedGroup 6 0x42b663b8605215922be4578a29157e4b4c5fb53b799662fbc55b88a9276a2882450cc9d155e2f9c50d93b5114122464488bd7153e282c63393b58bd64b4a9d9c4030e0e1c0c31b871f0b424ea641c849aa5bf180c2b292de8e234d747888710a24f17a48934fbf94360a641098603055a49342fe84991f7d4d4e31b86d2a5fb17b423491268e234d1c388823325fa44b408b8248a6830ac40e187c4a5fb15d497e852d26a5498626192609073160c9b94711a68e4b7411988390e224d0414882b101ea1f140e18167251a179c24083dd18e243b422442ad8bd20a6437787510d9e084c8878fb92102168c79585f102560eac2c482aca73b443457f4711907208cc98e934725ba4d0414882b101ea1f140d181c302ce092408982d7040e187c2c1928d0bce12041ee937f18c61d2c38987110c6e168c65f47118e221c4c3b6873f0bee17342a2534190724c749a3939d18d631dc5548be10c0a17a41199393268e4b7414c877b0e124d049d4539d8c0620e42f4931d268e4b749d98a9f273a2f5a926c21524994ece41c934725ba08cc9c9934126ff4dfc2fe50eda1da1c429bfc76b0e064ea241cc83926fe4e6c642537f907231c49b1934725ba319498e8c830bda0f7c5518bdb26fe0a649d6c7631e561c3414e924b0c4203d48804839907231dc41c93ad273631ea9d6c60310724d1c631931d268e4b742f68a2a916322c42f68ca290734d1c96e8839275a4e6c64b53b1a71a126a9d6d34718d6181498e85ed215b2aa450a8be125a6226a681ccbf15ba305c4648a450bda4b4a41cc23327264d1c41c82b10f8a39fc9cd93410872179c30f928d083e1664291851890734d1c41c8a9f10724d1c4488839275a08cc9c9934718de4c7496e822508660f6c02d8c1d141601441e08d032761357e109821113d920e66af88391abe4eb4856889ea7130a740d187c4a15b4d1c96e843321594e1e2c185a4a15b17b498e9389270e21d26afd3ad268e4b746af8aad143217b4302931d25a62f926afc233272642b44d48433044a0f6c02d8a8d14f601441e082151abd42b6119822527264c749a392dd086617b430283db00b64ec44fe89eb078242b29d8c60504224b4c5e280510782357a9d6d34725ba31b49d68aaaa71308cc9c993470a424e229d7c5ff1e714eb62f68605263a4eb437f829917c54eb61198705274a3bb29d5c3f306760bda85bd0b70b514ea62f383dd274f100c9d2c0bd0491169610982990b4928ae5068aa111264b4c5ec48b1958a28ac4588bfd25a70a640a192d30c294e8e10885a2a7430fcc2f3539f842249329cec299224d4e2626185e707e64e229cdc23304e609129ccc2130ea94e1e14c9386a72f09bc7af53958e1a11229c9c0cd04914e467588fd31aa14e3e388870524354e363928758a71722849b08ca304262aba9bcc48126f2150a9c3c6030dde1d449c58a8d270e2a9a9c5c2131e0a168c1e0858518494e2619384f0a70f161495153858426168a9c1c2f921c54e062f983df0d891d3e18d84f08d971b2c3a7537f95460844507537d842608444f852fda5fa0a4a9bdc4c326e94de62c1861ca0ef15d483b46278c4e1b6c1825377898613c27a5d3111e964c9a9bac33f0a294ae62ba92b8a6e7120430e53718aea13d29b0c143058d4b7696e9360a6df084c163536d890245ea9b5c48125194da66358565153d4d9e1ef874aa5fb4bf40e193658036008c19353638c0a180c6644f4b856a08e495a861f1e9610842f3536198ca11946315353a6a613ba9afc4c30bcd4d0626484c726814d762499064a6b70a6437f5241a48215842b28ab8994318143018ca0a3cb47947b553598be217bc5995357842242029aac21103b54d4e2f184c9261d4d46234846719994d3e10782bea69b33341ef8caea69711a42338bf4a69311946524fdf8402093c0758fdea68f08cc823534588f603449015343897216142a25341847e0094120c101261d08fe11f824100494cfe15882d4a67b047c0448122a67718143018cdaa67318143018bfa8fb71dd43ed533788ca2c7a1d0c38507414cd610982be85230ac4148531184720ad4988826a8cc30a347a585e6818b03143308146a63b4c742b2856115554cce9998cd90aca2b12999c5610ad22b0a991d3230aca15845705331992e1594556532f8aca158452f532d829a0b5a995c5610aca2b3a8a1c57b22851a8e35186d1057e0b1c14e813b051a04940d1806503b94ca611c82b5051d4c9e11c82b505194b8e30292e2a64b1b3c163532399fe15a456f532188d211946505237804a08fc91b531da63a325298fc2e707054c762b48aa8a6374c6c2b4856715a54c6e67a856b15b94c660738426a62f263c2b588fea62b31ec2328c84a627262c2328980a62339fc14650ad853242b2987c1c305254c365a1846516794c2e2bb8ff8a613119446e53079272119449d53058aea130c28f84eca607158c2b288faa603083c79552ff994e2ac492d8a1ca59715d496552fda5d2070a97dcb2d08ca2cba97ccaaf08ca2ac23ddc5790f7525a64b4846512d54bde09d8fb28c6b18d42fb52f58ac642fc8b952f38ad61bba978c2ff225f44bc8b952ef85fe45d4897d12f0e614bb623b810b05253d4e2f98f5295830f7c56052eb88ce31ca974c4c909e54b9e2338469199125de233846912ed4b9639386d0a5c7))) (q (q (ReplayFast.packedGroup 6 0x94406d84430a8e0574867422b8be229f425987ab0bd609dc0a18f0b217a1dac3b987750ebe1c9436b822b0942127416284850906433c78b859d153e3fd478350cf83e6433a969c29d26ba32849ea85eb25a62bf414c8f2b041e270a969c5eb26ba4f5465085f10bf20a642f892d3053205c44f652d3a7aa4eb2652caaf17ce0a64795820f143522b60d3935d194a11946608abb19424f542f5917f17e622b49698a24a2ff08cc14882b1251a03d430f87c50902160c33081a307ba3c5c8bf8448a7af0f5c2e153d58ad6158c55b4f1b9e3643ca9e9d3a50bf54f462fb876b279f1c0c9d348b391662b1c66e8143053243429e6c275048d4eb68618beea54709d479c50bd8e861d1c3b686d71e162aec85e8bf29dfb088c9964d0385fe3082455c7330d2e3bf20d3d39b1156069c3888d0318f91a8e13786a29a07069c38888ab18022b24670847d1fee338c1098d03198a4a8c9a38ca6a5470a642b286030bda119c1ef93ac91574e6c21692a3034e32ac4558ff5190122ae95181a7180a2b342b585eb19da340c9b192e711554a8e9518d03085a4e6c0d38aa318ca4b742b186030bd610cc9e6875d0e5e45d461053cd85322f6a9e5c33f0a354a8e9cd842d08fa3fdc68181a727964a8c9e78ab108ce0f7c9e653cf8ac64f3c2338be9195a084c9df90f302e228729e7c5630c0617ac9e792af02e222ac4f853cfa77205c451a52a3834e340c23e8ff7085a4e6c9e58613251e0f7c95193cda5de10cc549514b8ac608548a590f2a547069c23e8ff727364a8c14c8c0713e24df40b889f10ac643cc3998697034201442198bcaa797158c5fa8abd19960a6410993bf21e64f260b88a26a77f1ccc39586d70ea24ed615f93b3a23e168a120c01f04814e2e795820f141d4d8614c8f2b2176083c51a4d0387e20414681531b8e4e4312963c20f14394a8e43c8299107d4a3e558829917d149de2af8f27258d496607a811ea29b0dac1cd511984de4b42351c0d1048d169610985a5092e0b1a0ebc4b30b46073c0eb92771e2d138e1b58213053217ac30a86a703c201943a2875d0e5e138c2a082f90d461692889c21305324d82868c6ef0d9e4dba833d31b0ac215942b18ad49e9711a497c4f17896615126afcca321e5340e1198ccfa1a24c3a658c6031e6e45ca651c6a70e65327e14c82131e2d069e9cd81a6986711a42328ca297f311a42328c9c916311a42328c2c834f10b40d346938532084c782849fa6a60afa0d3d35d034d0d3e17f92e2834f069c21986931e4e15dc2af8711069e17b4234849f186622c468183df193e4bc45fc4c9f9536223c503d2d3140d30ce302860319b12fe64618ad525a628f224fc34f0d263c9c2bb8225034e4efc219855f1e961c449d7849e91570a64453c2130eb342ec377829d2231127e23485ed27921f1414e849f0eb242ec43dc6050c06333a3acc9b1152a21040288215028635840478e58893f11a42f6849f0426344c85d449f88d2127c2c1861d276612043ac87bd8782419a3acca990b0a2a5a24fd3cb106e269c0a182150b464d4c162434f88661a4c79385770e223d2c2af81a7194242b49d7834f0b0618749d98481093e32d461b88ab166e2ae45118cbb00a205f492c449f8b0a30cc55a88a7193e32c41e08299028611942f5849e869f0d3c3098465185a328c9c5935325450d3e112834f196a22ac55c93b514450d3e1a785eb1a22357c559434f869e0f042d285a110761d640a1928e869f221c54792d313fd069e21987110d263c9c2af8577229a069c43f8c0d182e27dc5e882ff22d201441e0834e834f4ebc0d346a387720e6a0d3c6010d263c9c2bb82250e22157c219914d08d24ce47a593bf0202039c07a85ff27921ef443d91130c3a4ecc24081a70b0a2fe45e78c0b05fe1a8a3decc0f17a61ef45fe53b38c3a104c20c91a30a35444e43d8583034d21ee2348a7f14f22a0c3dec3df25e1069e234847d034e2f34457887b13e60f041ef805104224ecc0378d61017a06ae0478124834f11a488980610356069c3de93cb87824a1e8b492868f7b12cc5e4887315f21ef44f483df0dda0844897836d06de384418080d8a22712cc2a287430e4e45d488989e8a7930a240e190d3082618828a6cbc717d62fc453e8bef078212cc4f68d5f02e245342d453bf8d263c9c2bb8233261e0a4c73f90d302ce4efc79c53c78c3a4f0e20f851ca77f104c20a85ff0c3a14642cc53b7a78a43de3ae84b321ed4e3e10a8e58a15b4c8465093b69457085456e4893897217cc2c2889182fa13f2272c17109c91bb6225917f0a851a4e9cd86928d474e3c9b346938e2242b4349935d18e51a4e856869326ba31da1a7c6ed069d1a4e85684330c064efc51585eb0e224b14448861308c64d741198c1f112628346318aa100a2083c0b880d103421a4c3514a2b97ae4f0c5ec4891912228ac9e1c46d01a2041499e53bf8c0642b438884690bd64b149ae8a2aa15b1c449df8c890bd61c449df8465087642b29dfc71108664efc96293c2a78b11943028ab3143e4b4c45253c388ca18142168890a783104c30e53bf8bda4b149e083df0bda119497893bea7831194302889717ba28449698aa4a77f11943028bc5151a221496989fca58b4b1496350ada58e42b29deca3b25a623029ddca7f02e227ba457c4690bda22ba9dcc5eb255d) (ReplayFast.packedGroup 6 0x3d4158817504661f149a081671e7209b45988f0b0ed61c3c2f3928d07ba44020d3c17502da1c440eb81a70e22112c99481050e962afa225c23308d22964785876b0e064d742258abe834f05d4388816d03ae11a42f48711034e303493b935d10f64ef20d3c4690bd21c443018565034e0a6429f82b526524c9c07a8105034617e445785cd0b9e1eaa29fc5e90c06159496f87091f6208cc9ae8b3d08970f7c9d341a7834e1c442259329020a1d2c5fb444ba6ba2fdc1198b010be211a41ef85f70ed61c0c20180bd2799075e5f58ab303ae2fe4633810526522cc478587750dae0a649258ff5053a4cd465a41d797d62acc65986030aca075c64e85e92789075e2f4810526523ec4598417582da069c3888cb70e22069c672823302ea0a4407a810519a6092405e8eed0e021c349b5936682eb1c440d38ad719ee15943018ce508d217b4608829925be1bbc38a86cf26ba334c1ef817524961f1407a81a308964d9c3d58c8d0a7e3fd42d28cf882eb0a6414e8f2b041e28fa0b6c16d03ae1edc94682910562187c9ae871104664a2c33084211dfa09249889067022e0454089861905ae160404c817507362b345198b4705f205c42f890c08f6f1edc0eb816d26ba1ee45668abd0ac6119c1ef87c114ae0ad4994932701ea068c41e47c183ae05b43dc935d157a08cc3db85f127a51ee63db81d726ba05b49b185eb0ad61f9492580f511420a643e08cc925ce1ee23e0c7c5034615ac459846725ba3fd466593c90f8122ce25982990f8a068c2b585eb0ec61cd488b8544915b3ed41e148a18f8a068c92580f526ba30145fa846707be20f665291248fcb0ad49ae93630fca0a6415a829d0ad617ac41e88a11fea4b749c548a19996119c9b0483d853215ac109883d08ce2cec2f88634907b17ac79547e5a6ba2fd41198249017a4e723dbd35d02da4d8c6558ab127aa1edc158861f0b063bf465681d308c64b740bac2b10c3e0a449468efd0b064d740d3871104664d043e2928b0cc2059c0d18e7f083e09242cc81750a32045417c853b079a0e6a3e0cd5f0e891ede0b68be9251e4f545588cab03ae4d749b187b70f8a068c6328ff5195a084c50e81711abe076a3dbcbe926ba0a7415a8b2f0be21edc96e8ff5195a084c31a47b7856a2cbc2f892ce83af4d740b69363034e33bc6578ccd269a4d442b181d722fe069c67784b30ac62b442f58c0924961f1407a81a30f570a6496f87630e2a1cd422487ab0a89075e0b681a7195e4d740d382b118120a74677856326a22b449b185eb190a42ec7fa8cf082db075c0b646b98b2a13962df80990b79075e11981d705624a3430f84130cc1075e0eb81a709ca4d74119874b14fe4a8c988883d01ae050c2fe87730cde4e9407844e5834e075c27287c503464d7435c87c10f6e1d2c3f247b7853215ac23485eb0c061eda3e0c1d7034e13943e086b98ad61ae43a5935d17f64d7499c8469222e074a3f3c72f23f91f9666c8ff518ed1f0e7fa8be08f834d743a58bfd1fea2f6235cc29925fa175435c474b87be1ae611984690483092405e90e70bf9075e119935d034e1ae492587c503ae1d2c0d1846901ea2b1c1ef8adf0ac632943a8861f15be158c0d18583251605d42d082f907722ab4124847d022a0e6a0ebc6b90f8a068c92580f5034e4d7499d84690bd615ac12081d71832336c14c87b987be1dec31087152201075e2b584690bd6075c14c87b78ec61cd488b8f16848315ac92580f526ba4cec23485eb0482306466d829907be1bbc3bd86cf0e2a11249b78481092e4e1c3124241a6ba4cec23487b704822ffa3dbc59b0ad61f140d1924b01ea11a49ae85eb05324b7c3b187150e6a3c5c2c1862509024d9c459474b95c23fd455646b9834e139615a92a289c709d412242418482074e2b585eb03a61bbc3b192af0ea21cd42d181cd1e2d09062b5846907be4bc45ea82330482160c2c28c15067e27ec0b8821121e61ca4399872b0e1a1a5c3a8819b0b5205e41dc851d17ca178426784cd08fa333c01280f500ea0c548a6844a83af306c7fa8be483a7075c3a8872b0e8243cc0e98f1682db4f549ae8711046605b414882b10c3e1f142c1928b03463bf4124814d022e045416b8619040e02642c0839b05f205d455b8cbf09ca28820bad2ab1e2d05b645693d526ba09dc0b6846526424be496e87e517ce1f9c7fa8fbf186505b6456935d19424f540d3871102da0ad4994932701ea068c85688a109c61ae441d814302ea17f235cc5eb05324b7c37793b70e2a1dac2c18625090241643a544e394fa27b4221c17104573c6c2fe416da7aa4d74115924b0f8a03d40d1816d156e2abc53e8a531076050c78581758ed61dcc3a08ca50e4a40ec221849c82db1f140d1924b01ea4d7465085eb02ea2bf459a87b70f722cb414c92df0ec641cc38a87351e2e2c742c1847d1fea189459b84810426327c271874b210232c4019816d07820f8a0bad35d194217ac2f8817525c22fba0bac5f126ba32842f592e10be21f140d1924b01ea1f0c3e08be71e161dac3a08ca52076110c5eb8ff517e24eb435c817502da0f8c97a4ca58e1e1d042248f170f571204898422ba6ba32849ea85eb04ee0a7465292d3156e1eac53e8a53096617c441d81431e1642f43b487730eea1acc39286d7093a0b142418f07045617e2783c5dd04a6)) (q (ReplayFast.packedGroup 6 0x50be2ff835f1f993f1602281f301090316a0b81991f89027e04f81290189469e16f8373234e0c1285fd0bf22e93ec62658fb0a85b15ec27a542b88f6104276bc3cf1dad50a62c89030a84f0ddc17b4629876a18a2a12c12b0cbd508e2f9817d27b51aee781829f0d75508676481931d59505e01594168d5f1a04357541f832e1a2a051c0a301bd507605180fc9bcb379c1a58de4a837057c284818aa833434c0e04fc59f8a085a7c2c1f71f0937ae0958deaa82f0664029541580520152a09c5690ace2a52a08c0192821372601080190ae215bc1944d2b84520a02692cdc91a5634926d7c06100be36ba34dc15b039a1a6aa08c0210651503e0748d90930b26144078143127d503648888df02fa2612a05c4c30a4213baa04c15f0311501e007801507c91de61af8778a80b0edc1d5849aa7db15bc9f65403808e012412a52338b4248cc70b54018af207aa9ffc41506d14ff60688f5ea7f749b4213518b8bc2462c22f52c98e161c0c36b871f058e4b2425046a384621a8a9fcc4cb0a2d4fde1368f5ea7a709b480452898e7e4f4a899d2890a85429624990a4a1d71bbc89986cf090243ac16050f78bd643da9fac41f21a519660228658a7e73dbc0c653f18a16401a90cc3ad05c60cc22aac1c50382059c2aa40b1816248629f7c13701c5372607780ed1b914fb626285569ed33da42e045bf8b2616fa9f5c5930aad4a1e1e08567250d4fa626587f6a7cf15441bf53e5a3d605b2052c0a5013e100a9f1c22904a14f861a48eeea7bf0fc424984268b4b15ac2d253dd81d603a46a050e7a1ce17da9edc229053e09429ecc74127a725dc0d181eaa7a31bec1e152fd898a13ca3fbc5730fed46be1d391aea14307e4850521381d2484a7d8c56d25f93c5e03c8fb09c2f158c70b49778ac63c5a4b4c97712d145ce2b19172a0e315ec83851658ae245926e9c46b1ba5040e2388102a3c715f49a0417f809205fa06cc04701b145063019140873b011c8f1439b873a185c1cd53cd869a4f2e01680548d171a2c3228053000a060a815c0ed235e0d2c79e87610026000c81553c580be3e0a979c5eb25e543762f590dca2e312448b85395892212b20a7c14f278a12449ca536f88d64dba9cad39509594f260208f4301a94f161e88b26a77b1d242c750b7a16e17da9dbc2151e554eb60d181e8a74f02642df539d80820c9a9cac475164d4e2e09d9196829f053c48b53878532084c161537f812a0b4a9b7c48f09594dae01d805aa6cf155c941cf1f0a3908ee11d9282a6c70a7c15f5361898e0c442764dcb9b962f62971c46725c534ae07780e91a554d3e3398640a05b0544816534d983a11a4610423d864608f29a0c4c909dd4ce61f982f6a66b07240f75311835a076a6e9c48d211d372e2338bd69a4f372c69e8dd31a4d0fb618883ed08214bf62c88556a5e331bc2348c84a5c304040638122a5a729f42348a80a59f11a42504f0788d22f5a081c1031e0d4ac61f885e69e8f08dc7a352afa14e0922955c03300d14a4e1198246a51f0a5c887528b85ce009293bca1d02fa32a291ac21f03e147f6179837ca3f71784279517f85324d3a504ce7b14114536088811ea29708c42f3513186ee0e62895c23b0bcd449604585c4a22f1cd42a2502585ca430277cc1431f7139ee8128d491cf639c26bfcef51afe3be2886c2290bd24ac2880c4ef0bc6131c264824921e7031c01250c1846a08dc012423d8622430211dc23b0479433e20b85e6a18717a494950a587e23c72812d0a5204908f611e8024a183034485650bd849609241188274a15b458c1248235004942960cc81931a9d3ece14f82951f6541ce068824aa0cb35b476481971d5941661fa823d0bcd412e03c912aa04b3a6c73d8d5c9f7f0104193823105d53ed605680af0bcd3ec623e90249e8f044408e4f1d88e2116278dc14f00da4642783c3f908b53bf61e08c1e9d1b01b40f6445da0d211741fb837e9d0f0bfc6584b2d87be119c5964e7f83460dac2a34e779cee3a342a08e869c2f12cc2a1434fa68e0d3a652c2b105190d3e1a78c9f02d90d3e1198ca5069d357e60485a2999b0f7c2f893d0994b32942fa84e29997447c15f4cc98bd64a9a652c16d193b0ad48014c098b061dfa59dc49122f50d3e59d8c0902da30cc64e88af069e327e1589002869f05b4217816d18664b1463d8aad17ca0d3c6154c9d967630246374c33891a4192604c43102d92fd60b8914a967705b42489184965b4e543b141e19946078256fc16d147f11dc30c48b384e60b521a7c299069d22be63d846718dd228617f8c2a90f7385c2ff8e20907b0bfc60f47ef88ee412a3f6c58503a51f96213833f087105b6119816c8f83119c59d47b984460b623dbc5e70f57133491a474b820a0a3a38ac5f10bf11c4618684108bf312cc2b18f1c8b4b1f9c26f453f88d2286a0b6d04702d90ab62b190c28523149c9e541d789020dac22341a78d421b3a0bac3f3214905b6388816d02ea069c65387110466075c1488105198a3ce4124826d017a44345a141d78e2228bc3888ac919c2180c2b281d7198a119c60087ef0fda09dc1568ce31fea31f20ebcc0105320414238932924962d0c14e8fb302763d1c63e41a782ea05b438881a7052204145fc81d7056208cc3e2934102ce4dfa225d1fb0805075e388816d034e0a440828c9d17f2) (q (ReplayFast.packedGroup 6 0x11c0fe8d8d0c7e002c32a82011b16530486c5489826a03b4a6f949b0c7e1994a44549b80aa0d2c6cb8d9f24d63dba179c19700ad0126024808f1b0e13dc6cf83670bfe3f4c29c8d950b360bcc1a38d9d0f3a3f02179c2f30d5302446c742f389ee0bcc6c481931b16531c02d42f3811e361ca4d8d892962081c2cd84f7011e361ca4e8d99074e012c3548d8d05e6368427c90d91b150bce2d5855105e6434c0f881c28d5301840e686a8873b0e7419854f58eee362aa79c61b1b2553c620c8d96a9df0d5c6cf54ed892e1222a75c3471fe153a679e8760a9cf0a5435d54e5a1a60722a71d4a31b255386285818aa9bf00ac6c454dd86ce367aa6dd4c10315536620e8d96a9af0ed41db8d9729ab10646ce54d3801e363419c84f721b15346a0480611b19533e12681888eef142c6cf41ff83fe36840f98d8f29821ddaa66c1f70132363aa65d4091b1953261d282df06e5531e00d818aa97f404c1a14185826a011c127877d1f3e3e547d4801103091df6005800d0ef9523e79d8d9e9fab186c6ce4dff8132366c1d383a9297e365a3bbc0911a2e02546c380991b361ddc6c58fd51bfe062a7eac0911a2e02646cd80951b0e1ddc6c5948f1b2e3f540c5548f812a361c0488d17013240ac6cd4fd58122345c04c8d9b012a361c3bb8d8b02c2058c7b74dff874e0ea46cb8dff1b391dde03080ed025207ec0ca87771faa0ea41d58d93291e3672a62c0ed0cc7039c6c141b383e6073406286630365530ea518f01298314246cf54bf884a36727e0c3a91f8152f61ad8d9ea97700440c154b9825607dc32a41fd80c207f47cf54b786aa367aa59d4171b1152be6c8825f1b055276a57949ca93704a4a4d549d80960e9403180911b1e52c4a59949d1f3d52d62ce948ea9671b9490c54b183e607d40fc8d8d1b16506c6d054af868e365401d834500b552b60e68d8ca957023c8598d17295206640158056a9530d2c0478d16a94f07340c98218a94b097c6c854a384b636428f7c06123dd52866c6949fa13e3612a4ec12d02523674a4dc41b1b0552660c98d88a92f080c0cb834b0c5152561d383e58126366a0abc1f500920f9432e86a902ae057438d81cb1b1a163484e81c10a7a0a1498740b1827604a40938d831b0a488c058549383323622a48c41b1b39523e30d8da0a3bb148c2be91dc86a70d4c918548d80da04927dec603291913fe7b592d909fd3dbe20a85e69bff107c7b744ff896213fa6d4c1f71f79368e6d181d5039a36a26d1cda303a237faa46c6050c0e2e92a45d1d71ac9522607680e0a90f147429b53f9803a0d0a2c8c59127f15216317839d0027004c1984e8b9d163ab40ca8d6ca907063ca048fb0a903024c6fb547da8fa1feaa3fc46911b551f646f814311a951ee05b8108a8f315ac7955477852a247aa3ac27317891b560a186d5093951ce14c88f0a8e30d2c1a38d72a30317a479550f1852a08a414f90f0a22f0a5c0d682130d753d567858f551e050f2e2bb83caa17717ac8c04e5ba62206b488b869e9c2b15a485d4d53835a1aea6a3cfa31e05347e72d80ed1c29347625385c49a3334746a38d19039a347a6a3c1d103aa351a6a2c40d06551d9e17183ad088a1d9c37186f106e1347668e8d4503b2354a28ac4cb0a2941862bd906089db15ec276546f924e11a4491503780420fdc0849036a8db25d4234898aa8d711a44b65469924a119c4915467924a1194493522b837a48ac04581eea8cb180c2b0910ea8c7124c30e47558bd21d52a30c5670b45517e1b58e16a8bb18ec39e43e787ce005a36dc6e10db532c62b18cb0a8b70f5c2e254598a2e147419f853aa8af15cc2658556912317cc44853a78ada164c27252cb8a5615d49d392caa67f09bc8484f0f85624cfa330c28b1e1e198299fd37f267d515626594538b2e155a961c295053e3c0c15f81a32585514603681f0a89f0a7c944c607052a3caa651c2072511098628e8413234609842f34745a3c2328c3a2544d8826179aa21c17123c10bce17984510709202e7da802487430e844058f27112947668469036874322542bf883f0ae222e41d088bb2886476445a882502e208448f087330d4e4c44433816d10154c4614b931084c7098c07354478bce14749b3cf6f26cd51060dc82928a2b165c28a4fcf80363f3a9b3c2610311228e01e807a87435104a2382f926ce132c26784cd0bc245ec8ec88b50a4e222417f8895114615dc23c921f09260e8401e944b81960092a23d367099622e48ec88b522e61cbc3b894470bfa22f2a24c25b23454d9e9b388bd288f1494a20d4410d714d9e9b394418aee22529b3d1d9116a1654a20883f104a1f9c45c93eb22f64d9ca049445883214729b3cf7127d651042ca917b056a4d9c9fad3f503811f9e0b887e723c1510644a85790b2a5102a21d1d9116a157c2b585630ace20fc44a88b91176165ca20c2211ead476644a91d90af6477aa1fc189287b08d4122543b844a50e62be91dea86b15f42775261a4c218728ecc5210a4650d48ec8894a86f0a549b154358af6225211dc23b00490ace15982d5a6fe0b52a19c5970c394f8e2cb8516a38b0fc48fe4e7582fa4f8a6fbcdf7238a352a6fbcdf7032e06547404df79cea066474f4d2f825e049c0998df68d570114023804b1a5d05de0f9815b005607340cc82170d5605daa18c4970291) (ReplayFast.packedGroup 6 0x53146c18259219d041e6cf85af20323642071c509031e097c1558d82818b0b941a940bb8ae607c205cc12d219502de6c5824f0cfa362205ac0991b0e345c6c780b51b16186c1558d930576345c07680831b3e362428480c51e0252b205ad20129e5027601080bb1b2e038c6c280b7017202741da83b3075a36846ce8d9908aa41641c2409da342360c05a809d0322368408381571b3642cc0498d871a2e03b490b415782ae05746c341578176365ca5481911b42055c6ce81b7011e345c8d08d83016a011c083821b1f9506de0db8d8b02ba0fd46c3415d8176365c8d08d83003240ac0ae41918176365c8d08d83047e363c04c8d9b06aa361c815819086ab0d540db8d8b07eb023c1dbc0df1a2d0d5611f8d8f0132366c05d8d97036e362c27c91a11b0602d407f81291b0e023c314423f8176365c0db8d8b09f246846c180b5293203fc0948d87011e025c68b94971b35086e09a94f2836f038c6c280b90042006400f8189031614148954157803e055c6c594cf02ae362c0db91a11b0604dc0718d85017202dc05a809d1f2a01840318d8d1b320a2493885530bcd06de6c980bb1b2e02748d08d83036e4fbc33686eb0cce055c6c58137008e02d47ca81fd29a506de0ab948f1b15055e9b981571b1e041c0db80951b0d041e0718d850042007c08341b782ae363c8d08d83026e02d404e862f01da06460488d1682af00640ab815d9a2e537402d4157a342360c09b80bb1b2e038c6c280b50042007c0cb80ff09f236846cf8157020f01840318d8d1b3215440e481070709055e8d08d83016a04dc6c8809d0c5e3e54076824d049e361c6c982cb0f0503fe37494070671038e07191a11b06017c05d8d97016a024404a80991a2e361c6cd80ed074e3e0a071d1a11b0604bc05a805f008e055c32f871d0cae3e840c88d8b01c636441278d93049a03fc6d0861b1b3a086c6c681911b1605748d08d8301fe368409780b50042122c244843b088a36641c2837d0a7a15240db8277056e0b2c6c38619092e0e1c6cd421ba342360c07f8da101c606446c5824f1b26186c6ce812f016a017c02381570cbe1c74010848b087611146cc85510709055e8d08d830322362c071824f1b2603fc6d080bb1b2e0ecc7ea40e39b1e06446c580bb1b2e46846c180e3074e52548598d170eae361a07fc0bb1b2e0ed40c88d8b09f246846c1812f00be011c05a865d0cbe3dec37580ff1b1e52648d440ffa342360c0c88d8b02ae36441278d930176365c1da812f016a017c023865f0dd6197438d86570ce6086c27c809d00420b2415b82770b1e03fc29e843b0122345c04c8d9b070a3f446cc41578176055c6cb421b8176365c1da91a11b0604bc02f80b5013a09347ca41918436064400f91bb01c5064605d8d972342360c00f83a71b36025c04c819101260aac68b421b9b3e1424a4780bb1b2e36840abc3b501c746846c1805f025e027405a8f948177144c68b83b709ee038c12691a11b0602d401086d91b16093c6c98d91017604a409780db1b0e361416580b70172427c04a8d8d1b1e05740cb81831f1a18fc9a7805881771b646c585131a2e02ec06fc1951b1102ee01080192342360c071824f1b2602d41db84f70a1e09346c880df1b1e0b2415b823f23de363484f83f50175037e8d08d8301c636441278d930a26345c1db84f7016a02740cb81570596361c076868b1e7a037a0abc3b702ae14348d08d8301c6093c6c9824d0042006400f86c682af02d428783b709ee144c68b819723de36348d08d8301c6093c6c9824d1b42367c1aa81570436017c15c949e86ab0edc2818da10042006400f859b0b3a366c1aa83f5250a50640e4877f0ae618641ed83872061086e0ab821b001a47b435646d98eee0eda289d4bd0032016a287c0190a1e345c1ac805a8a1f0edc071824d2342360c0108019003e144c28780ed29ae36446c38da10db214346c5824f1b260b2c363d285056d144e1db8d9f0a16141c6c58da1032e0eac3638d8e8a1f02041db84f72342360c05a809d01be3cf434594f4876f0084a77834281c74fc46cd80e30126345a071d4db1b1e4fc401094ef07ea0d0c8d08d83013a10646ce813701c63cf41db80ed2166361a1dbc4f72342360c05a941f1b16143c28980b71b4236141db93c4a9b71b1c9f8d4d5004253bc1a184f707ea46846c180b5013a04dc1d48f9500be1df46c28d8b016e143a179d3f11b3d00160cb82f3000a0602a47c01f299d46ee126818ca35346ec8d4534f868a523a314d4a90c52345a8d0c0b30491116e1c2837f08de116a82cc54d0bcd143e28885e68a0b14146cf40b5816a007c0c480b50a1e368410294e28a1f02d400f94da86eb143c2f340b5813a008400c801f1b16080c10081f503f636846c98d8f1b1a02540488d871a2e416413b823f051236141ba81c30442362430d85991b3a53dc05a83f91b060e140768d991f8e4d3c8d054f7a1fe367a1bacd8b0402364c1018da11faa362c0fd8d8d040636842a88d990a7a08046c990590512361413b8083013a11148d086790dea0dd282ccd8b03ea363c1008d9303f636341018da1003e07240e0854f043a416415b54c78a9e179a866c54d21993f060968fc0a9670eac363c0991b350aae6c38129049a363c02680ed0136364412d8d93299a0aec15586c70c8652caa60c1350c86))))) (q (q (q (ReplayFast.packedGroup 6 0x126a5180051b0600ec68b818f1b1206646c78d9f013202542858d9b1b0e40ac6cb4011801a362c00580051b0600ec68b801101da36446c3825b241d00460028d8300c6095c03181490c8e1ac40028d83026e36740978d85001600346c58011016e363c8598d89009236340af8289213a036e05d9270809352d4024407d82b606ca031c00b001a362c008803b1a2e0114a6f8f7480230274030806300be36346cc8d8502be0a2484e9271022215cc2278618801b002c0028d830076345c0ab86450d02364400682b90596361c0948fa4801b00ec68b8d8902b2002c00881570c7e3e340c0824d001a1a6407f8d8f036636340c180051b0601f484f817f025e3612006c0051b0636240ac801102ae18fc7c681811b22002c01d8d17008a03b406d8d870caa0b2c00641579b12056401d8d170056004400580051b06014c02b80ed068a36446c390b3012a09640c88d8f1b2a365c6cf821b05ca401c20a84f71e7646b4858877c801b018402f800d1b1a361490a8180829300146c181291b0e42cc09b8d9d0076345c02c94a929e101f60028d830076345c030805f00fa36346c292150cd503fe008800b000a360c01d8d17012a361c094866b1b22093416480b700c2017ca5040b7800a360c04a8d87025200ec68b804523e1004601d83b6801700146c1803b1a2e364c0088d8f012a361c07680b70022363c0058d93002b00ec68b8d89005600146c180951b0e03b404c8d9b026a01140c4940902c236340fe86432935004601d8d17292600ec68b8045000a360c6c98135002a3e7c7d4866701fe362c12780e30022466a07fc03b1a2e537c00580051b06364c09a803b1a2e011400a86550c7e03746ca809d1eea53140ab8d8681bb00ec68b802d01b9005600a8d8881c7093c0c040dd8076345c04e825900a642cc0a44015801600146c18d930076345c0cc80151b16093c3cd4015a9a2002e0028d831b2604d401d8d17049a00546c5815d001606dc6ca8d8901c6366c85980991b0e363c07680dc81c73624005824d000a360c01d83b901c6363c04d80ff0c7e19948cd40dd81ba3df4a0b41b782ba002c000824d000a360c09a803b1a2e06dc6c78099012a366c6c3834d01da435c02a41b782ba01846c6800b049a00146c1803b1a2e06dc8598d8705763eda0dbc1b70dc2367c0af90d929c20aaa0dbc03b1a2e0d3437b8d9f21b214241e28da082bb00146c181350076345c02286550c7e19ec0db80e302ba363c6ca949304b10aae6cb84f7047d06de0028d83026a00ec68b8d9b216602646c38d8f05763e920aec0051b0604d401d8d17008a195431f83b901c6363c04d81579b1203fea5582f31b2d038e01d8d17012a06da00ac00502f208c413540058076345c022809d000a026404a8d9b1b0e005437080ff01c653140ab8d911b16097420e8d931b2e04ac100834b24a903fe6ff800481c70ccc6c5803b1a2e037c1998d8b002a3e34071824d0e2e001404a8d870132366c01d8d171b1219f491e8dff00fe080c6c98da10c3653b46ce40e3813a039a00ac6f7000a02546c380991b3600ec68b841d0836365c6ce834b074e125c1e14005a9b2363c1998d8b03ea00ec68b8197000a18fc3708f8d01fe05740718183002a0cd20aec0050c7e1b8407f8d8f0666362c0fa803b1a2e065c7c6809d1b360e9c19880150302093407340ff800a18fc6c783331b1607d401d8d170696366c071841b02ba3672002c09d01ce363c1998d8b049a52440fa803b1a2e065c1d980ff025a361c85994a90322001400390110d1d03fe01d8d17008a03fc0718d9b06960aaa199c09d294a039a155cfcb000206420aec3b30dc200ec68b8045066e0ce41a5800f2166057432a4259805a0d3402b42578252361a10dc41d0832360c09b8d9c81b7093404e80db0cc5038e27c80e31b410866226810a809307cc02441b7820e361a0c8c34b00ad0526a628d86807700ec6cf4049839a086201dc1491b4200ec6cb835b2462007402d403b829236840488d8f2962024c6cd808f1b0e00ec6c18129008e0e9c1b38191281e4dac6ca8d89068e086c7cf86e5036e08fc6c581930091086e030879d1b1a064ca0d8d8a8323023c6c3803b1b06024c6cd80911b1e52c41b383a70252086c0c89484843702446c794b10076360c0498d9b074e023c6c3812906ce003c1ce8191868e4dac6ca41498122363c0a48d970126366c10d8d8b293206420a4c5830163106430e403b87ca023c6c3809d007604b409581271b3a364c6c284251b2e52746cc80b108aa0df40888287233900ee354809d0076365c6c8835b01ce016c2118259003a3cea01dc1491b2a00ec1b14149874e023c6c3834705ba106c6ce84971b22023c6c3809d1f56364c19882bb0dce1a040a4423f874e0d1c7c8421b86ce0e9c0488fd3036e363c6ca86e5068e1bec1e241919b2e16740fc808f1b0e0e9c0c88d8b09f236248d5868f1f521d24356858d04321dbca53853d0396364c6c681c5050a09220c8cd9f06ce064435686e5036f0e9c7e9805b1b2a006c1a382dd031613dc19941918b3a023c6c390a10ede0ae46c98d9104b61e0a0aec12d1b0d055e07694ae820f3644126825f04b6095c6c194891b25038e0498d170132363c6cf8d91012e038c6c5819703ea361c04e810709ee14046c4815903063e3431f941701da) (ReplayFast.packedGroup 6 0x3ca40b6479b89264924310922f22d91e1637783c10e3e4ea487e4783896212f4313477d829a0b623bbc5f31ce91dbe11185750a5a516a3b0c56b1e6e496a3abc5ef0ad6443a3a7c59d1cc91c6e33587ba8dd7050c8e646e9830e05a2373c4690f791b662f6905c8d9342e42fb444987be441422480bd24b11b1e26190708d830d1c89446ad89622242354c295221d1a66247861c8d1f14848e3468b8ad24d52342cd1f1ac519e67328e1f01da35ba339c93d0ace250a336c597206215742b98f1e8cd702340f846638bd617b46184657a38a179a317c4cb099e07222dbc37b23b20fe406a8041007a45922d2c0411a8910962128da31b4d1636295858c84cf406c13342c38caa0b0a134d22704d116362ba84ee85870b0c2d28a4f134e45dc2c68df71f0220dc2db8a9702fa38246a880ed012a393a2dbd17b0b2a106428d458d8b4a10b4161858d04e629e441b91a3151e02f41ee8a8d1fee15dc0fe8ff508c62a4ca39840302864b222d2c5ff0b1b091416189a722ee180429285e527e639ec2db85a50c31144e2318ff6858720dc54d842d151e0b0c53c827327a618041228f390862293c2f28237046a2a4c4d391770c5e081c0c486570116039c32e817d152e148428994130b4a18642c6865f9c8a065469e458d8b1a23c42c1910328c6044232ece4d1c0e03b46a74657858629e413993d3048a17944d39177012a18be8d18e7a858719542168a8f153602f44d391770572089416182150c5e29942ff89a7086237dc5499409028611a43e2829d28920b141ee91948c5f085452780bd052a0a7c15f86cf0da21c0c35b85ff086237dc549817908d244249ed42c3842a293c3178f3908622994549829f08d23b0c16192888cab09bc804463d842a3b22317c5eb152a17b45478a8d0c5315ec7fc45a5951a11f447842c382860a74308855f0ac2504c54c8a8d098a14244d38a91042a0b0c367870325fa41c417c921b151d163623485a30ea21c3c546858d153250cc2cb85710a1212048188a9106d6402a2c6c7410966150c1b5858d04e620dc0a18a788b1b1c0c12580bd1dda23c48528a908a2714842948a948a1f15bc97e41578c3e155c14e81568a1b181c114875e8a1708544d3450989260fc483545059ce23a0c1278e0089f30d941ed449f874e40aa245c129028d051607681448913158c74344558a12063a227c3132859113622688ef052a23b2226c299052e2472222c5ed20f90ede1db8a10884b01946d18dfd03b2382a00fc01b003e0352211c1291f4d0cae00f802326ca418419543f5819a031c3d543e580823fba1dbd23f14150ebe2c9925e86c714b4277435b856e18821aacb7502862d6a1a9c191074e47221a8c1ad010502be057929e866f39d4a2e8890866b1514360827e8667415403f431f8156042a179c227049102d630b80b5055741fc12442899dfa31e2132c29f1e0618f416142578046070210dc5250d71065e0cb821b1a760654725421b8332064c69c41979c8634dc0cb8e4083c3078426f4205a0aa13c20ffc573037a07ba0fec5771e2507d62b190f6836f3adc74a81951b0106ce06690748307164c30f41818af2087c2e2417fa18209220afd0f509e1057618f921e82b7130c291874e82af068c13f414982e2169209cc33f2361041e0288d6c81ff127c2d140fd852a2492070c213270e4d4c2d14005800a36ec6d981cd1b6d037e1e48f3481bb087c16940b7a38e0994133926b219d02d61888323081e42b204ec237018e0922041c561268502062c285a080ff15f4279407d81a641d2031c37b2001014e069824880934d449a48cae807717b459640158afe412a008c5690b0a12e472d400d9a6638dc0ca8e3280170ea409c8654800f0ea422280fd0cf219dc37a865106e2001c0344005800a3aec0ea8e80800b07640e88e788007002c12680111b1600146c180031b1207fca65400b8022362c00180051b06002c6c681ff1b11002e0248d930022362c00680051b0600ec68b800b1b0e03b404e815f002a3614a6f8784809300340028d830076345c0058d8701da000c041807f040a537c6d080530c7e53048ea40158512431c84e811108e25232008cd91002200146c1803b1a2e002c6c380ed1b123f1c3208685000608046c981f51b1e0b2411281cb2191004600182031b4207d46c785b11b3d003601d8d17001a037c6c5400d8016361c00180830076345c0068d9303ee53346c78d9b020e0052006c00301060122005c003012a363c0fb8d9303e636340fc8da103ea530c6c54003801600446cb80b70006018c8594003801600ec05a809b001a36646c380111b2e00146c18d1700fa362c001863f0cca3e34a5b908509ee52ec3b0400d800a360c01d83b1075e0032001cd8700fa362c0028d830076345c07680b50136363c040800b0022365c02980dd000636541a884f729d2507a03ecd89000a360c01d8d1701da02d46c78081282e18fc32386990d6203846c686c900fa364a070c081001600446cb87771e0102de05a8d8f0076524c68b40b5801600446cb80992966366c6d083a51b320bb46cf835724610206005824d010200146c1803b1a2e362405a8d9b216602646c38d8f01da505c31f866501c102d60088d9700c70ea4a6a4011800a360c01d83a7076a0ecc6cd90b3001b368405a8d9c8017002c0068d8b0022)) (q (ReplayFast.packedGroup 6 0xfc4249842705e2179a144c59727d103fe09894630c0631748258bd1053a160c07f417983662f0a07fc6030c121834502821501fd04c6302860318820a24621894b030618143018c410512310c2b681790bae1b4434482070b820ee40988c3b0c16172c2108c4526e63d12210c605207e0ad4587860318820a24621856d202a30b4210852b04363fd461e8a01031e30fc192883d02fa34222ebc6050c0631041448c430ada05e481f85d70b961db435b85f7188a187c10d829d056a280461f8f59161d1a26302860318820a24621904b1792183415f829d03051086302860318820a249d38c42851318148258bc902f20a24302860318821a2481f42898c0a40fc0bc861f053a166c0988c3b20962f24304860d057e1b4c31b85a905121e744a541798c0a412c5e48603188240fc2c185970b2630fc6218179056a1b2a0bcc1790c0a180c620903f0a9e1f120bcc6210c0a180c62085931886165c61f858320962f2481f85cb0ba6413c0de8a911bfa1d4c39684fd02f21fdc2f3842104d61b2a3fbc6050fee40fa827c6050c0631042c98c430b2e30fc2c1904b179240fc14687f784721b2a098c605026210c462246cb961e280431ac6090ba608543658890826318148258bc90c0631042e5860d0fee310c2c9856d03060a7409882070c691fde302904b1792180c620903f0b9618342fb87750dae413c2c1861f053a0afc344c20704262a442b981bd0d121fdc2ac807120b313441be504f8b9618148258bc90c121b2410a8a00a09740fc30185cb0c121814158904b209e123c6209059188a187c0c1858318861b240a99264a09f18148279059188a180c6208c3b2096120481f82b10c16172c304861f0306160c62186c90bee081c3b982d70e4a04ec24e5059a73640fa827c493209516fe2b685bea0974a3481fc6070c062dec3028b730a12181c5b747db8dae1f6a81bcf2914c91b3636684a09787499c83481b9178540d6310861d053a160c13f85db0a893cd62bb8f349e4b18147925031819a43ca2aec4cb0ae64a0c2ae502b8c0e12c42f48f6b221e1dac395850d07fa476a813c5cb0baa439a80cc57d227d0946843816c82f708a40bd82a904a132961198ca4a01711b483c4ffd9c923f766a081951c9d3f662c28dfc887f04f41da43e7887e0f9a7eac5331bed3f462f785610b0a1b227e5c0790afe07c26d4c57d147d167e94e84a10582167c6d44fc7852a34aa7e2c46708911d2e119874a9f6f093c3424fa981a244d4a154fa7817a3bb27d2c3b9216d14c62988600810315840404fa189761e0a7cfc5eb21f10a2e2f3828b28313bce14b89029aeb35d46bd93e11de53e762f185e5234614627cac29711e13e4662990d515293baea0c855a9aeb3baca388d749f1f2dbc1e08b8c9f1b165c9304ef191261b2e36585a2877b161c1de85a09c5f039c8b54e29853e39d48748f6a9c4b420c70b40db81b607a236dc6a71b4d0e7616e823f0db60c12007d485001e0e72228c45123f902e624b80b89c27083c10a8ae09c1f17ac2f68cb69c17085410988ce876b0b741da423ba74208ea1dac04b076a3e726f6ce0b1c2615047074dcf8bce2f0e1fc83f700491d3e3a78e5496b32d6460d829f178534be7108dad1bda373c7148fdd1c49035e06b81291a5e04dc717402f81d200ba715c3a707560e947784df3949226e410989fa9bd70eac2ce83c69bd317dc3b587410d9207342a2413187b21702097c57309a606ec2ab4127824e04bc09481351c55049e6f48127026237ca6f4cdeb1bd11a260de868888d711ac25646699b4240d480e40e3826a093c33480e28f0f017c3c340b9874a02e47c74f83850e51ea7bec531274d202e7b5903f0105030e01c880a805f00bc0e880a101853dee08e812508e204427bac06103e63e7a1d6c3ad1fb248627b1c475079e1714045839e9ec315f429684f523c645727a8c5e30a2d3d2e24786209e6f06ec0b44f1fa49e0c4c29c4f01853e3d8ca114efd8bd632c276fc5270d713b5e2cb90309d87148c8ef4eb78ace2e1a357ceb70cfd085e10b86af02953ade33380a280d70e9403544ff8bde13fa6fcc607224d34ae14f8d2a9baf375c9ee8df89d2b51ec7a881089d0f24dc234893a9d0728442b38a169d0322d42b188b89cf3329c2b18caa9ccb024c1d14e5b8286249a725cb4f0ac62d5a460c8c11186158c46448c18ace15844604e43a8221042390c721130d390640289330286253271bd16d1c67106c813908e9c3f164ca314dff8bca53926fec569270919b6265866c8f3b3ffc3ce4db785ea4332071c20101c536be1bb90369b4f15949884da380c23f121e2c3ab07890d3e26b834e875b0eb48e84da1874e53aa6cfc57f1eb50d8e2ba83628b2314942c8471188f21c426cec5771dad366e26593e29b33087ca004d978052015a6cac56d27d5364e2bc92349b2315dc7b04d8f88ea464a6c6c46d209d362e2b78ffc9b1315b4a144d8780ba36ba6c2c5792669074e30181d28fb717a43ed4d838ac644ba6c0c04724491e0691787808fdb180c3f64d6f8ad24e7a235c46b25d9351623791309a7312547a540a3825e028a69bc03f05ce0e2419442198156045c10c4d33a39e3b7a68fc2b71ee11c86408814312810af615e87209a2f49fc2fe4b2d88f23cca4d3c207077216a248ec47127c91ef62bc90148f3b) (ReplayFast.packedGroup 6 0x449c62b41b58262198c03e8b7716e62df45bf8b5b08ce06d42bf8a65053212f20dac07d036906be0988571035e08b6793894a835f198c09881af045a08bc2b38bd30ace31842b58a9b0c220f7c2b8871b16320a8c62c85970ae2132c63082310bce14ec789888f0a2a31348cc841f0c450a8e2b387cf0fa2184423385ef1ed61dcc3ba87250dae3c4c626888f2332050c37582a30906167a38dc07d1a0617c462c85f70b2e515c3b581a324f108be3318131045e06ba36fc58b17a51a7603e91268bb701f4953458b80fa12f623392a6845f01f42338571045a08bc15984bb8ef61c2477680bd244108be23383df0ae201f411782b30dde18543b586c3097612f47858bd4897b01f478181a32222515462d44bb80fa18543618b151636132c76b85970aae0dac0d18f250902189414e910f0ba209fa159c2951e4e24ca117c46707be01f4258822f045217cc3af8f230ed60a542fb8bd4845f01f457c891d163508b62b8807d16e62df45bf8467036b4a9c5ad8f2728ed06be61e8c57179a06bc62885711dae0dac23383df286612048768446835f30f45bb829518aa315c23383df0f9a1f2c29e807d0bde06d487385f7221e1dac2b487030e1e06bc90d858b006a469c9b98446836b315c2f78b77052a30f423387cd0f9614f403e8583152e15a40d7c5ef052a119c1ef90e70bee1dac3b886bd0e061cec90d8035035e176c25e84bb060a1e0c36f80a10d3a0a0414182a1036906be3af84fb045e08b416e86268263198c09881af1ff636546138c1f16de3074611871b05662c2a38dc46707be1c6c8068c248e373cfc2b184b300fa1ce42f98e8d0b06187c14e871a856709c4159500d8a4a3a7239cc4b90e7136562c9856d075e155487d8d9508fe09cc3e44ffb835e04c43318c1f183a308c1ef84671ff6309c2b18655201940fe92d8171041e1b6e36d8732a01b2f145b78b0b201a347c612500d852a08a48a04ffb96de2f1414a8c1f08ce164c2b68183053a0ebc2aa8d951842088444285c102860ee43664d9587b24a5a2aac55523fa50623a1c579044207aa39cc2290be61ce4806874326f134260b88a008b7b02f47af43af9ff641646ca41af8262198c03e8c1f18562dbc60e8c2308ce0f7c0d78bc51e7e0ebc2ca917b1ee216f492f8481053a309c58584b30be2403438dc4b300fa1ce435f8e8d0a8209fc14b8a8d0af2087c38d43af9e7e0f7c6118c2b184a12c42f783af184e3a342c1925f1a122c2a79fc22927a62c2a746c07d0e721d0c4bb81a3035a366454643af985630942f78c2309620f7c1d78b0b0a1a4b520d7cc1f08ce308c5b78c2b00fa0a540d78f71053a16f461385630ec63e8c4a38a970ba209fc86a81a3151a15e41108e8c8b7b3dc42ca84cb0b7a36220d7cc2b052a119c6118c250bde06bc6138563152d06be2c9856d0a6e06ba681c5ef096208a48f245bd9e7e47f4a2341af8b7a02642df41318cc604c4922904b183e2dbc6138c1d08ce0f7c0d78bc51a0601f4139824b017a4172681c131248a412c60f8b6f184e06bc5e28297207e2a344a387c9843a1df20d7cc231852198c03e8295183a119c3bd87251962416c68181af09021f1e3758884835f307414a84671962416c68182fd277200dc03e87631f461d7439f87c90f8e187481a8583036206bc85d90fd06da03dc01d80b921d5416e03e84670eba18dc4a3855d090211dc03e84670ec61c3437f8705094a1122827d04f0b45412e09892450cc6307c6158b6f184e30748258c22a09f08544fe504b80fa119c1ef912709660a545e293d3161617c47a9c50d20b5342611490c281f3188c14040f781ee03e47c54b799e162c4a2aec61d0b064a548c142f587b63bba098c13123fa0bd4a1985971dae448c2ae857327e90bd617a8663183e2dbc6148c1d1846119c82542f585ea14ec336c5151b363cfc33642f582620f74331807d183e30ac5b78c29183a308c61285ef08ce159c25882f500fa2de488741318262185c7a98d090262118c3318b6f1852308c825c9fd0a6a1804a3a903f0ace01f410a8f2b053e09bc585503f852a51d2684c1310c2e34247a9c4cb0b2e3b5c30f8f3f288d342609884630cc601f460f8c2b16de30a460e8c23184a0f7c2f7856709620bd688785ef08c60a545e28f6b21ce1dac05e850d27ee2c2a098c66300fa04c41b58f3f06fa0bd42f382271a12307c5b78c29183a308c61283df08ce159c25890fb151a0a5c7ac8bc50c32152430e925f09022c2c7a984469eb34e6441c8f249a13179c2cb851d26ce187a5e1c07d1c292de614b90fb15192a5e03e910e8263198c098912321f6307c5b78c29183a2a346118c250ad2119c14b8a97184615a4331807d0eba1cbc92d83b6952f01f490d87070e0a1cbc8ed8b79152e0a5c37f4a05852e0a5453c491d8bde1aa22a5c54b0c3122862cb861e8baf0a5c2f7910e826318642b9941881ff00f483a407d8c06175c03e903f026203fc48e895280fb10c403e40ff826203fc41ec4930c411fde11985e680fb180c2eb807d186a180c62f903f0c16409c365c0bd20e91a2661c88a118ad175e09884930262387c07f862080fb01f483a903e88433f8c2f3407d826240fc03e846d09264adc6c683eb04661edc8ce916d004a3e04869932681ff40fc15a8131046603fc1f8842128c649b4a6382928843))) (q (q (ReplayFast.packedGroup 6 0x1c6c5bd40e196b62ddc5be856716fe2dc401d866300fa2dbc0708b7508d20524a3b92a682932dd42348b5b0ace01f442f83550bfa4a9c3b58773053241ec3928a6502630be494d84a081c3123c34c86211b3e160c14e8a6501c20f4409d936e807704c401d8ff51292075c098803b02920dbc33185771e4e253c9e982730c0214942bb82d5053a0e1c5878a01187e17cc258822307a617042c18336870f09cc30085250aee3c9c4a883df0aee3c9c46b84b10aee3c9c48485f30a1a1ad473a436f826200ec1b78ff512910dbe1c38149026200ec2bb8663123e195410d894b129e24cc4a883df096201f446b8909045217cc77f942282930e1c25d89690cc604c401d836f0b7a05244ab894f1f2a01f4478856b27a61bfc82489088b7b04c401d836f00e2364a2c5c5950a6d0dbe01d813103ae12ec1b7838712d2198c4a7858b0ad623c21c3c1311fea00ea1b7c4bb03ae00ec098836f23d6118c1c386630aee3c9c2c5856312a5162e2bb8f2712ae0acc2bb8f27126615dc793807d0dfe1dec3b687251ed6162c1dc894d12a24db424d458b80fa185436b85771e4e25442ca8f691ee10e1e8f585770b264e9c11085c1070e362429b436f8aee0dba25dc03b03fa04c2116c56b0ac62a620ebc131007605262bb84ba807704c43318149007608b45b8827327a60b54586829d0452075c5478431185e22c486a87ce845b00ec0a48131045a2df4621858b15360a5c13993d305aa2c6414e822912aa11f47bf86db18b9162e7948954889315c4a29427f80de0444055902c845b198c09881490076162c22494130b7a09cc9e982d5053a1a9435d8a91161e08a411681ad04fe1afc3938d0923c11aee352827300fa1aea36dc1ad04fe1afc12587051f4d1aee23383df22ae1b62352c273052e0b0c12545bd84e60b549e98c3d1626119c4a78229053a11f47bf8f9088932ddc224891e8b3f089c122444996e611f47bf81c516f6217c23383df14ca074c2c1861d0902106c4ea81710422478439487310e661c343848697088e3bb422481a106d602540758dec8b1704c40a4803b04e63ca49e988d7287e092c8bb821d1cf500ee0a4803b186e30c42b3813116e212f4616866303ae2a3c2c58465086230ba2c5c58b178d00ee0a481310cc600ec35d458b80fa229a2acc5711dad00ee15987cb0076310c5e48a91042619545878d53045b31042b8822c87631b6c8f0403b8566119c3e8803b17a62a6c2b583b1163243c462e85711e4e25521d8c26f08ce0f7c03e85bd0db100ee01d846707be0ec4159807d0ace1d8c7d1822911e224cc9cc8f590f9a3c0c2c1836b12a6068c2b88558876300ec1148467056611f47938571076229e43e68bd08763119c2b3807d0ec63e8c14f8d2b01ea3854161933c807701f423382b30ace1dec38483df0b16119c159856700fa1bbc367875d0d4a0f7c57c87390f6a24249cc82131eb23c9c2c183b10ae2187c30e8b17053a12040d68cb10b124e1c2cf803a8fa3119c159807d18aa2f3454a9413114d1f2e0e587451e52253c4aa857f0c32118c79482b30ace1f2c03e893311ae0a7c9db47cb87be15fc30c846303960acc03e877b0e12162c39c46bb96ee2dcc5be8b5b0ace119c03e81b50d76229c532458ba2764e5a0dad477053240da0a4c131029206d46168b71097a30dc61c8c310ace198c9e98b0d0b162a3c3e5829d0fa211948018c2e8fa330e49e98b0d0be22a5a3e5d3d3161a12f43e587cf986a15c479389488f9708a425981ad21aa0cd423285830efe30ba2c5c5f10f9612f614b8a8f03af3ca44a441b5829204c40da84bd03ae311463084670cc64f4c58d82290b162a743e68c5f0ae23c9c4ab47cda242074a3c1c297153a162e794895683af198c0988149036a075c25e858b18864f4c58c85f108ce0f7c03e910f0bee1dac38184d98a1a136490d458b8ace162c9e98b0f0be21f2c54887830ae2310438a8a008f074f4c58785f100fa1e0a3e5c07d0afe1e0e30c8463221d075e0988149036a12f414b81d70e8b2a44794894a83af04c49e983df052e198c0eb87390be21e0c3a28a988f0717c479489530e8b12cc7a94739949e3ca448441d787be184c2b88f27121217c42fb876b0e1e143425889511dae075ca1944bd96fe4f4c57284bd16f61aec532871b8e2a275235dcf29123d12f62b884bb9e4e247a0dac1490262198c61e8b7718ae31540da855f06df3c9c4a741b5835e119c1ef87cd0f9601f43ae877b0c6e1c240da8c53152e17342f88b1322de497c240858300763c942d190531dda0dbc1b681f303624b8c01a80f6836b01f48888b1324be165c54b85ef18a106be14b8a951e52253a0a4c13102922dc461b8c31178e06bc23189491ffe30d47998a8f035a06d43a242a38d762c320d7cc310cc606bc5b841b582e227fa0d7cc39052a176a0a4c131035e06d461e8c45188212cc4a58f291522052450041b58cc604c40d781b5054612f4630856708ce0acc62f8bd500fa1854361871b09762c6a38dc229053e3c0c86a81a3153a255c36fc57f00f207ba25ec131036a0acc33181af054612f436f46238c6e159c65185a2856728142bf82b2897b06bc0da82a308ce01f414a84bd18ba158c89344bd836a198c0d784bd0545167e0ee83010d0d12f614a858a8547119c62a8bcd18a608be14a807d0ac2) (ReplayFast.packedGroup 6 0x90601d80f90f3a30a401d80f90f3a090419a8354870f13449d0435584661e749a6935d184222144fe8c1f028608541ef93cf0d9e1d44140d3b30589090601d879d184503e6218843901f224cc120847520060a7424880f90502255c01d92b508ea0d5448442819e660aca120c94701f303e423e8c2b01f200ec23e8463048103e601d935d01f20a04233846918750a0607c803b0f3a30ac01d8241a6ba307c1ef8233048103e601d935d0922400c95a829d01f2184c233828117923114587835587a24bdc25640f980760d5415183550076124495a866318ae2f3458985f101f10d5601d8491256a4d746158c1f161608cc66643358ace30a2159d47312650a8e7998fff069d0a062338c1e81f301f47938f33207a157c9ad8a9480c74acc1bf84270042039a01dc28100c600ec07c846f07e2124c70f94630c4245ec15184611b6e4acc1bf8657084e008413140f98502018c07c803a854704241fc8e948503018c01d82811fea074e24981d28503018c01d8ff508e20fc42499463214a18848bd835b231a3fac8b640f9892603e20dac471210d06be14a893281f345ec71b40e1856e400a031c03b01f206bc03180e112923ffc13981b481c3018c0d780f901c200ec4a48fff186a3ca454781ad178e30dc10984bd06aa09bc1514063807603e40d78063050214240dac60127a606d2140c0f904e6018a0dac46f07e2124ca3192490b32141c9fd4063850225540da828108b206bc07082b30076198c03e8335179a159c30a875d0d4e1cbc6cf8a7913d2159c0b8868b2772137c0d18bd1095e018a19ac1b5050211640d780e1056600ec331807d066a504c1c38281066a23c222cc46912990cd601d8d9f035d0a060da81af0cc63ca41408c5517a6313454d856b111e11a403e8a06850306bc79481b501c20acc01d866300fa504c1408335179611a430a86a71e5229e41598f270ae227a45e88171035a1a2a19ac663007603840d781b505023ca4a09833486ab18041f884930a12518c1ad86210b32141c280918e866b3ca419a846915261424a318c4b0b062fd45014335866a0a7441e433580fa385454984690a164a22140cf2928260acc03e8c47152a11a43b18fa30e6a124c28486a518a5075e0d68334835f00ec24981af0076251c0e9c3f122de187478e84710206186407385492566109a0dac43101f106be61480f9035e10c49a641af983a2f140708c23007606bc24784810cc601f42b381b50dde1c7c3e38c20835f2f140708c230c3a160c33181b500fa159c3778751209d03e6070803b0cc606bc0e980f903ae124c61c8d8f189e11a43c1846f1e66116454e41d798c22f540eb84930ace30e4627828106aa2a7222cc46f07e2142422c8c5f06d606b4939435580fa11a45e182950ace0a74312858327310a0661c8469052a01f43b187351f461bfc382846f07e21424924845918be03d41b584b30a86160c312829d05021774200840305f202f44ab9099012e474a0ebc957091e461207cc03b092603e40eb8c3703a606bc070803b00fa45bc58c85f11b1e31342348355221e11bc3fc4355989a11a430882970bee2a6c25d895481f300ec24980e103ae2f4c14a8c370076074c23781af0cc601f41aa8c4d08d216f42e883f10a12492422c8c5d01ea0dac2b190bb0ec6160c7d180f88b7b075c61b803b01c206bc0e98355189a11a45e9829500fa443c2b1850918b90d565e9829506a908be259850c83af074c0d780e10076198c11781d7092645bc2b385db0b7a2c342f885f70ed61af43a08d9f0a122a3c61a86a5835a40d22dec5670b7a11a458885f1205617dc624876b2866312c25992f507fa14322edc2970bb617c46cf8a4e8bb70a5c2fb85db0ed512ee2bf84ba8bb71d042378d9f0e72142454c84b30a1a0f7422c836b28c6160c70b41d78076124c117803b03a603840eb81ae897701e43b5907b05f2474c04c81f083af075c25d8bc7185e188414e9199110d12ee0eb856708de12ec2f7861d0c42160c14e85bd08d23124a1983f1230e312a2dec5670d3912ee2b3807d221e17dc2348771179618dc30e858328c20854501422f8076074c2478d8f045d0d56310829d07a24e2c9b7422f807603840e981af0ace0d540eb848f08de17bc34c86210b060a741e8822f0b2e460c8c4895286ab075c2fb87710c6e123c2b38621053a0f449b7813b0aba465c499422fa30625420ebcd9f1409074e61581d3045e06bc070803b18524d342b384bb03ae0d5225dc297151a251c9e984710c322c2c2b985f1184e17dc3b5874128c642942c1945e86ab01f488785f1161508be0d781d3178a30a407082951856198c9a685da83a730a401d81af1856123c4a381d316161a641f89021231a452a0e9c5670be217dc3b886370ab906d614a8bc4835f038401d86631862308c23781d3036a311c23487f918ae01f40d786ff0eda4f4c5bc41d3979a00ec6118c3101c2074c6238c5508d208bc2848c5283a700ec611848f230a253a070c03b06aa2ddc01d8b7d01c22dc45b781b516ea11a47ad8d9f0ae229945bd836f03a506d62478d8e81c32ddc5be80e10076198c5ad8b6f086206d42b3807d16e22dd42348d9f14ca0e1e9cc836f8b06518a070c03b01c20d565b781498aee3d6a070cb7f16ee00ec0708b6f02922b940ebc49322dd05266cf850914ca)) (q (ReplayFast.packedGroup 6 0x2852618c33f27f63dda617c97308d22622616c5990efd30ae8f18c23831204e2610c5e523463d4260fc29517a12d2e2f885ef16951ee60a687b8915722ac14c829514e13076303860313c52c369758c66953b2a745984909961a24225facc0108d22faa5eac49306b52f4688785f1179f17bc5924b7996f23a1c9b1946e979b178c11a82371797457483b47618ec231f25e4c8fd052e24aa5e3cf83211a091a5e1c29716c50c660688fa9048e0c2618c830921812dfe5bf8b20966b2d1c2348b3496ff11a458e410387e2040c98c4b7d848a092c06690c096f740c41244ae395c60a6414a8a4a95c72b8c14b8a4c96f34b6c4864b7796ee29642b18a5c96ef15942b58b4c96e74c0c98b4281846a0a025b8d3d5156615946594b11962251fc50e4a419482272c4d989e115f227d25b7d43900752b5667a8b4f15aa2edc57c8c0e96cf0a5c8884b65862208d43e64b5b811a171258dcb1b052a0a6453a4b1b95120a5c5b54b198af63d6a57aca5f052e2bd258bc16d19da301c5a48acf15f22ec258ac6070c062efa589c4911b1d2c4623488de961f0a5c4674b0d852a0a645374af9835a3d52572d35d01c12a762338b3c865f19ac1974a9b9a724be42338abc9533023488144ed861e13b254bc1ef011607aa501cfb501a925362f78a0312992a5612d81689527181c3018b689523124c236916c951b2a348c69462951f0c742764a8d892640a2532c569154d281e3028e14940b15948874a038ac215a456c4a019192159442248b1916231fa4d3cc6d08d2320a4abc29d22fd25462be81f0929f28d42348a22929b33ec2b28ada92971f3485649498e061bbc202936891e3390449988f11f72235a48fd36b09e924767a78fb492132a0c14b8b64916311a463448ab950a0a5c5b348a787d2109a447c469141d1fe696e92c5221d1f4601e8d848f9f0a6453647cd81a6512a3e5c46708d22e7a3e3d031024914462f08511084d1ed62338cd6821f02ac087470d8c0e1c323c1c46712f11d862348c66801707dc0054745a8d6260a39cc0af0bcd1cd61f987b68e6302ac06a409f81d2027a26cc3df09b11c3614b92f2884700ac21146bba1a6071a151d2b508360a8a35cd0131e750cd62c9856d06690ebe455925a83af0a7c0eb41af856e060a07cc2231ead00ee07c81af00764c2c1d7894684a31ef423d82508caf15dc35c455582864aa21d7c47b01a2421c8f5861902da15dc35d83e9082250441aac11126790cd62aa83ae835f00ec216835512aa06bc32b84630e1a0cd41aa861901f2251c799857112ae253447889530be2119425982ad12960dbc6f441af835e0d549e989088caf195c1aa89548d3b12c42f98e75223e224232bc33506aa255c32b869c8e531ca439a89768caf0d543868957035e4f4c48485f10bee1dac39587410e620ac465281a30cae187c2c1859712ee254a32bc1a312a2020c4a981bd0cad1cc61aa803b123e3e545968946866b00ec2af8ff906691c6e2cb911c8e174efca2142b387d21eda0d7c03b085a0d544ab870d0bfa1dcc392876b0e5625540d7803b0852253472083e90e16251c30982b308f2128411980530afe0ee42f384af24a20be48b183990f6e3f8c1b589512082254a386c355129d06be01d842d035d1c2e1aa870a835f03e41aa81af0e1724cc1aa894f007617ac03e895712aa253440285fd0ace4a9c8cc84650ed6251c14e894b0e8214242498d8d12a618941b584b325991b6e2498e36835f51dc0d78b5a8d9714048bc4335866a308a331c08b02490d5601d934706a9114e07681951c890fae6d58e0103aa38321aac03b085a0d5401d866301a211ec30c83eb28560e5c1f7c14d02490fae23d861908a60fac1f78123072e481a091c1110245114e23d8151205a047c1cb83930822114c9314663807611ec30c86630b02034423d861907d250ac6e4933d0d7f04442a4d0a50a92518a331c03b08f618642b986630d770344352c47b24d24292331c03b01a211ec331812322c60442331c03b06aa03449fb847b0c32021c03981e704924d142f290250a763e749f98df713f9177604685db822204822dec9a723a50d561aa842d007515661dc9208897b0dec2ac44618b2e071222cc1ad29cd0d5601d80d1217908b61c9910281f310a401dc03b01f24e6c1164281803e0922120c31f20e908b621c803b193e03e607c824106a903e62308241045a2f2c2348bcd01f2198c03e89e908b215dc10d8bcf050216f43b08a78850308b422c80f90076090414085bd056511665e2822d807603e42308241097a1e742de82b3007616f41e9879d08b215dc10d866300fa176c2ee822d0dfe1c9c32bc8d712a2496c47845dd8f3a15dc03e85930306170414e820728f223c22edc03b0f3a253a2dec5770442142e03881f0897b090407c84610076251c25d816d275e4e9a25dc57904425142230c24108710fe639b8890848303e401d81fd0482251c23b922d210e0d3a120c94f01f23fd461140f981f209041aac94900761e7460e424181f209044a442a384660ad4845424181f230c423b803b0546307207cc2411266090407c803b05031e745e242418482255412080f907f20d542b384590076198c03e8e4105020acc86888f08503159c0e58d9f11ae1d1410a82810d963bb2140c7070e1618dc36b828087f309044a34355929e) (q (ReplayFast.packedGroup 6 0x361477686eb022a046c5d08481211d354e2fa92a28ff3474c9458014879f1fe417dc5f10c0617d413a856305f6354c7ec8f0b25ea0ab43b582f90e823ce422691112056413c82985771e6a0f3c6ce836b1c2e160c04585c0a0a72364828c17111e5413e825946ea05710a430185631fb20bec6a985f504ea17c41568f39089a44448259467205636bc0ae84e2a0973c2c3ba86d70ed21acc2f8829f1f664f6c15f819328f940ae4eb817114cd3f666a982fb0be217dc3b5872b23c23d76477817111a9354e2fa8275048a3ce42bc822118b737fc0f542fb8ac617c430185f504ea354c785876909c64a8c2f282270bc6316c81581fd1b920e047ec85f125ea0be47d482fb1eba2df2815c5f50be2354c27192a318b64bd4113827505f23ea47fa8d8d8be24bd4785876b0bd2180c259875f05c21da42b18d8d1fb30ff425091109b1b3c2c3b587410f5e17c497a82ad006e12cc2b186031dae4444053888f02e229a26a9c5f10bee316c3b5872b23c23fd4681c9eb02e229ea62dc5f509c642f495182351b0a046c8f545bd8b7a3f2a5cbc90b1b3e340a59bca531dda295258bcaff15fa2c0c2f78f68909f17f43b887750c6e1b5c427846914ae2d247ec8b44909f213c59b48c99cfe2bea454c5f10bee1dd436b816d1cea22a44648b17172e0a7c2b4884323322b32464c8c9177e33b4629c1431f6522a64548ab7197e444c6554b979cea17c458b8607053e3da462d82be962f29cc4369113175d2a4e602816d08d22a4c5b4910e923b247406a413182622ed2500c5650ac22a22405c041213515560b686030be22c5c6a98f690aca28042aa8a74839f1d0430185f102da073c4058b970ac23da45408c0306a22d8a5cbc60315122c5c2b28f68901729f45f88bed06a22d7a0e7c5f10bd2184458d8ed7115612e42c290411016168c1b581cf214a298c53f83df0a192dc61e080808ff33fd45ee46c1989a443a250c2950532299a1f3ca7b052e2d72181c0bd18a50bee2f882ad25ea00dc785876b0e821ebc25987710c6e1cec35e872b16e2180c1a784a12222118c3fc830300760bec36080a71aa636340fe83e686070d14231834f09420ab497a80370c0610bc1f383031aa51fe655a91f7172d0c0e7ec904101022ac4232830287cf18642bb8bd50ff106c62bf902a814f3c2c3b486b30ed61af42f885e904523f1c7aa81b10a1a500c05383e6a0932be414f919915912a46548926d249140f642091f710d140d62b19034a06f15f481b4c59849646dc05e82f918b140de27785e309f540d625992f505f239fa815c5850c4513ee9c99100875b0eb427d5029852a24127a8cf51120d40364a18143131140168b1833300fe178c029494b8afa4d848f184f50646252a360c5850d8202020aec5e502b903e62bb80f89c5317bc714418587520612276c4ed20c108f611e93449ff7148c9bd41398a4604e27dac56723b53cd61e78f3489db131c2764e0f8bd2383a7d2c56724653e5623492a49f2311a482842718c06414a05bc271016d0cde2f98336857b184c15e41e18ad607827b4c469221d3d6698291dc9eaf1584899435386960d4a0fac60303e9099614a82648657006c1954201825a40120c2c12d29d904ce1008184800f04cc0034f178ae648aa725c12d28612d3672585670ac22d3273fc6df1cfe3c5a17dc2fb096a13727a9c93d101a050c4c14f519222050c3ff4f4f80823fca78ec4d71e3a00ea79fc923052e23d2792c8ff052e24b278ec613217e173c9774eff85320a544194ed7894229f414b8b5e89430a6414a8a6881e73a3430982951cb6249c48285fd0be21dcc97a866f0e4a0be42508de9069a481405e80f29d1b200c14a880082630a543098611175e38dc436907b028604c45c54b699cea2a1c14b8b689ceb0a6414a8a729c832f8414a8b8a9c6f2e6414a8bee9bd337a449a4e0d97360a545f84ded8bee1dac309861125ea459c6c6829517ad37a614a8920986f11bc61b8438874715fc03b804103e20e8c1038fa49943449c8138ca09a73178c69c90c08e23179412187109b9340849598c409b6f3ef496e91269b5701cc0214d9585d60cb6020832c9b1f3ef489344078bce0bac203939c9b1b0bfc5c043fd8bd212cc97a83fd0c6536265a48469166d354e5f88b37197e2ae457c8b9a967f33645fe8b3f174e2be45624d3986821472695c3f10f6d342623289789a072434233890e99eb1794388c71102b9335e3ba86d70ee218dc665c213199637f2666cb3108d22d0a62fd2e718bd057611a87cd02ba4302427cb2f109e2bf48898a5299633c1424c920a994b2a6c65292e7035a1f2a652cc5f035a328e5c8846517251f0697d84690f8131865fc8ca698bf4c846554c5d88e230da62dc213159919863e2924b0c42198430f4c37867e0fc461b49bb93760a5c4d04b0f961e234a62cc61320bd315e494829711f53126624892898ab210414b886898a732d4776935d19a13146286876a989f05b458d4c4d82da2422625c92f052e2402624c29512790fde266833d060e0fdca13445d891e11741ad488f911e282a623c46718f131161ef91409887133499c4c41891a040a61fc48f23050bbe01182ef1e1930f6883917e987724644cd8901128647dc4974c399f3a0cf486046279356482c4f644bf898212fc3134c3789264fec8474c358ac2) (ReplayFast.packedGroup 6 0x1ebc2b1876901e608fc81a894922220ff4499423f8be208fc3609464847f17c42fb876b0e5645cc2f4860309661d7c17091e1006e1d043d7876913ae0ff405340f38ac617dc3b48603144627941fe86a881e3013c06780f1181e15840794107891e1572079c5f10bee1dc431b84910ab903c62f885f70ed61cac8b982f923c212cc2b1804f019e1d043b486030bea09d42f490732546091411380f102e203cc37783fd14fa39fc22e8dca81e717c42fb876b0e5647842fa827520e64a8c122822701e21dc439d817101e6224c11a85e30bca42f48b982f90966158c3a081071cfe0fdc78e8ed6820f17c42fb876b0ed21acc05e872b22e60be43a08ded00761f445af8bed20620cf417b836b1c2e40ec2c182791eda1472079c5f70ed61cac8b982f90966158c3a08be31cfe2a22078c5f70ed61cac8b982f90966158c3a087690c0627ac4f689d31cfe0ff417d404f8be217dc3b5872b0bea09d4181804f100603c48f0880c81e33ce4746904b1001013e2fa8275019e0c0c11f8155020e03c47a98e630a7614cc1b3836506ae0d7c1a284f71a7a013c73040f18bea09d411f85f10bee1dd436b87730cde1dc431b876b0e821cac301856323c245cc3d7816b02e63ce40798315042a168c2c4858701e22de488840f1852a491c85e8e5b05fa02f406c80f0862b3c24617911081e717d413a85f10bee1dac39591e11e7208fc3ba86d7062a0854079904b1cb60b1a079c0f3085600ea18acf09209624ba083c303020e24f2027ce5f1cba013c1ce41078bea09d418185f10c06158c79c81071d0e443c2268de9217a0a042bf8ff3007a4cd2083c5f504ea033c181823f085642f401d853b22ee041a11fc15528fa398c29d853306ce0d941af835709ee34f47308e5d1cbe09647ed823e8607033c2f885f70ee21cec30185f504ea147c1bb88c120e623f441d88c3189a22d44528303249a224c7b483c108fa01e42bf83b9117e0a5401d8f91073e474c43483dd05ce0c549709236907717d42f885f70ed61d043b486030bf2138c9518227167e40d441d8eff07fa444259fc5f10bee1dd436b8beb042a50dc43048fd8c0617d441288231ed20a54951881a86ef17d453184390bea033c53188fd0a3e17c42fb87690d661dac3a0872b0c0609d42f4834517ee419c0b68c4d096647848b987af0bf205ac0b982f909c642f42f282270bc602f4a01875f1b1a0f8c5be833b05ee0dac1bb903b167e2a6c5358ca104f208549444bf78bea033c53188fd0a3e17c42fb827517ee0c0c6048561249a0ee48e9830716f930262bf80790ee61c9465a8ce31f22050c37583df1f6612046688179176d0c0e2fa85f10bee1dd436b860304ea490c1818215286e17d49518b86860717c42fb876b0e06269c8938295176e0c0c9494bf78bea033c2f885f70ed21dc439d876b0e821c0c39586030bd2158c25991e122e61ebc81a817309c64a8c85e8227017a1d7c1708beb042a224c5fb83fd1dda443c14a8b8918ba2e0a5fbc5e917020a7c053928897d7269c8938a91852a2e32531c27520e523f628f85f5019e17c42fb876b0e821cac3b4860304ea23f4833816d189a252425991e122e61ebc888803709c6089c5be83fd05b624ce05389d891fb17d42f888fd145e050c7d992a313bd23f62fb876b0e82180c2fa8563206a223c951910f0d830a544eb451f8bea09d428f90730871147e2fa82750be2033c28f8603063223f4833816d07ee2fd436043f7863217c42fb87710e761dac39585e9096647842fc8d03151229f45318b7d1126143454283df07ee4eea47ec5f504ea0c642f8851f0bee1dc439d88fd181e2fac4498c0b17ba300403c857f1f220f7c62e8bf691fb17d413a83190be217dc3b8873b0ed61d0481a90bd017a2f8c4498bd70fa317dc3b587031dda2f7c62e8bd88a3f17dc3b587410bea27cc4f89073254627b44f589d308d240d417dc70d1349033e2fa827505f6033c28f89330c0640ac2f885f70bea1f4454887710e762cec60488fc9523180c81588ce9267033c28f85f504ea0bec3e88603126640f4548902b0ff92a460a185f10bee1dd436b8fb31f723ce447649338bea09d4a3e8fb31e72234a28fcf350bea09d417d80cf0fa217c42fb87710e762a442ba893311aa200c0288c090a3e24fa604c4b918122242548c5f5087217c42fb876b0c0617a44778565209e24d43778479063a4c1c9828a90a09f17d413a90499e72113281ec60311f240ae14c856522223f66231912c9e6b0bec2fa82750a5a15d489f47d1a17a46dc79c824516ca1f42722c3112181147e28f891f1ad936167228207032607aca048e4c819f0bec30185f1019d252614a82991345033e2ba85f5019e2b7c13a85e9047a46d485e82f9017a44b47fa84630bee1dac3818949080a3b5a067c275217a2df4951912d0046046c6c240c9819e032482a4ef990362be440b43cf88fa44b217dc5f504ea0bec1e78ef91e7224f44948af911f53be61e782fb1df247ac23a895e8fa342f414087d11fe53be617d83cf127a17d413a8f531f663ce449443cf85f60f3c79a8c4d1aa607f45c38af9154931362f885f70eea1b5c3b586bd02da313481e904914de277c77c8baa9e6b48b417d85f10bea17dc1e787bd1aa61dac35e87030ee61c943ba86d70af2138c85e92c3046a02f45ca88691756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158419c8161074604f41ce839e827b08942b085f10bee1dd436b87710c6e1cec2fa836b042a224c31e85a3027a162418a83bd8a4610e21d1c42907450e7e79c839e874717d413a82250ac217c42fb87750dae1dc431b873b0ed61af40aa836b042a224c31e85a3027a39542c483150286130c47c91f722f208cc72d436b8be217dc3ba86d728fa482c4674339857a020402780cf0bea09d40b0833906d617c4743904928c90ce62fa827508520ce21b5d21d12690ce611285f10bee1dd436b87710e762354449833911e223bc49d83c11add0ce6477893f0422148c76442bd8102033c0b085f10bee1dac35e85f504ea3ce461d42a7898645e211fd017084d0586040804f0bea09d411f85f502c108fe85e8f4f236d058685e91b716ca0912078c245008243041888ff28103013c2f885f70ee218dc04080f10ac2058411f82a7042a49342d185830efe17c42fb87750dae05b477f9465057e0b1c14f849910cd0a9e2f885f70eea1b5c3b886370f1a3be43c5881702da0a6490582131bfa125415f85890b0e0a9c7c4423f8ac217c42fb87710e7617d413a857d057a224c9268a3f047e0ce41d083c1110a46dc1878b7c847f0ee4950823f11310ce645b83c111150af62be85610be217dc3b886370c0628fc41283390b520af47b480a710450ce61dc83c110424a8440f416181e21584040804f019e17c42fb87710c6e1cec2fa8275103a224c43e8161044a20d410885a31d92029c0e7c5830a461dfc21c4161809e15f451f80810f2a1e4c40e80f10ac2013c2f885f70ee61c943b886370bea09d443c81610b5216841058587039e029c43b41cf88d24b3c7a2812d1f0d05861dc83c110ea4a8443940f18102013c06785f10bee1dac35e85f504ea2204078884523ee4a8c43740f1910217c42fb87750dae1dac35e857d1e724b0c43740818be217dc3b8863702c202040788561073a073a18ac53903be0d141ab835f1d8e0ed4762413d854e04f416241cf839e02040788161009e17c42fb87710c6e0c542b08d5e862b084c90e89a881e302040b080f1019e17c42fb87750dae1dac35e85f504ea0c5419c836b187a2ae45be834118822b148ab85fa86d708942fa842f0a723b241078adb16fa4524011818c867317d44db91f72546279218ac08102c203c402780cf0be217dc3ba86d70ed61c0c35e85f504ea15f485e91b716fa3ce496180bd05f20c3c5cd84051b92311a040c16101e2033c2f885f70ee218dc39d876b0bea09d40e78a01062a0204449842f06d60ce41088d5e8673180c2fa82750bd21e8c53e87a514f22df41de80510042007416d834100b631046b38a7f0e6a0ce41ef85fb044e1b8c06080bf0ebe1304315436b844a14e454282111d9102060788161039e17c42fb80cf062a1dc431b873b0bea09d44f689a516fa008400e842f00b6020439a8341046631044e989ef052e119ca32408193d214e44fa8d6d097216147b98080862b17d413a89f915122df4010801d1e5a10bc5e9805b00a235b429c873504661aec5b581ad1aa9073e0b08da9009d0586078804f019e17c42fb87750dae1dc431b873b0bea09d40e78315044a0e8c2b08161042a224c31e85a30b06162421c83571ff60d141af83f71d8e077c762833b887e0b1a0b0c0f1039e013c18a816d074617c42fa8275129251944478b7d061e10e426385f502c20cec520933906d641021d1c0cf189e15520e7c0f1009e033c2f885f70ee218dc3b585f5062a0e8c0e743f782da22ac1d1c43902c3148c09c8c2302c2138a1bbc2971ed10c562fa8275236e2df4185843884f302547e5423f8a4630aa078c04f0bea09d4053cfa906222df2027c0cf009e03c405385f10bee1dc431b893d132215841ce88e0814f08fc2f885f70ac603c402780cf0eea1b5c2fa827504f23ce4053837728ca0c5410a924d058e0afc1dc813b053e4dbca34431588c63ce42f888d9062a0e7e4698af9119d029e79c85630c063c24888859f014d09e611f85f10bee1dac39591e10ac603c402785f504ea09e41bb946508c624d47ae83158bea0c5485e43779e7217d42268de9217a11d418ac3a31fe509e611f85f10bee1dac395804f019e2fc48ba827881e708549da40f1847e03cc078804f0be217dc3b88637062a15841cf837707ee51941ce8a1f13be119c57c8a291b3e26c21fbcf2912110e7e18a823f01e603c402785f10bee1dac35e8377073e51945c38b0d1f8e03d46e9439f81e603c414a8b8686ef17d413a9293017a03c418a8561047e03cc02785f10bee1dc431b876b0e060ddc1cec2151abd0dde50f8eed15ca28a218ac23f01e6013c06785f10bee1dac38185f5196a322c18a8f1515a90c5613a9293017a3bb46198cd085f716242c38f88847f10a402740f38be217dc3b585f504ea091411392a320e603c402780cf0e8203cc11f82fb206a089431e8303885e14ea17dc0f1019e03cc2b185f10bee17d413a907325460914113823f042a1dd436b87690c060bec88882bf07fa0a7c5c042fb8be217d413a90732546013c6f68279885e00ea11fc5630be217dc3b587410c06029c8878b1b206a2a42053c5f10bee1dac39591730bd2180c259875f05c2478401b87410f5e1da41fe80a7173503ce2f885f70ed61cac8b985e90c0612cc8f085f504ea0914113875f05c24a8c83980370e82) (ReplayFast.packedGroup 6 0x1f120b0c5411aa904f62338938826346dc122830b06364302095c30f2181041e5e18a8081e7027412485e3046a457403f40f182ba091a06fc16d1725033e296844e81030c5c802404f809e02044e68b0510ae17f43ba86d7019e29747dc8143029e2d1a067c04f0102245c02780811e522c9a040c04f0bea09d42f885f70eea1b5c040887f1056033c421917f053e3ce443640cf809e020443f85f504ea20442f885f70eea1b5c79c886d052a0a7c7aa82bf0346081c8af889a810302040678d5301c2013c3908fb31259033e040804f128102062f885f70eea1b5c0278081019e037c6a98e7501e2041c079812b053e48745c541078be217dc3ba86d7020e3ee48bf8143053e2eba083ca7318a62b32078ce750be217dc3ba86d713c6041c14f80f3233228ca06fc0cf010217c42fb87750dae013c2fa827520e603c406f88a91e72041c883812ba2fe28ac15f4107936a29144f1821326c5037e2fa8275009e17c42fb87750dae02040678ff5020e28ec569917f053e037a083c34f142a2aa45c5829f22fd03c673a8299069e2b4a067c0810be217dc3ba86d70ed61af402785f504ea033c2be91b716fa3ce4961830f1715033e02780810be217d413a8107019e04ac098857f027a03c40b08179042a159c94e8143039d05e602781070bea09d404080cf025604c42bf813d1e2601e42bf8ced1f2a46f41ef8cd882c328ec2b38a4481e301e42bf85f101e205840bc81cf9e2633820bcc5f100f215fc0788f130be217dc3ba86d70ed61cac3f98ced0fe20854926929d057e1b241dc83ab054a474ca1282f90e92476c2c741618afe3c4c519413d8be2288465f8215253a050c7898caa826317c42fb87750dae285464a8215057e0a7c79c8b8a825717d453140cf809e02042f885f70bea09d414a90730256033c06fcf391769033e2fa8275009e04c403c857f052a184c30887730e4a1dac83d916705f200ec06f80ce82633ce471b412b809e17d413a8f391c81041e02780810bea09d491681071fea32040a191991f660a745c5924b2526045c8f54107a45a1ef40408295009e17c42fb87730e4a1dac2fa8275019f3ce409840818be2013c2fa827513ee020454380cf20e62fbc3e18225182e35bc10885690772343c549912708ce2fec5f0810716fa15ec1878d44820f17d413a804f13ee305c10883031d9103ce2ba8a3e819f3ce45b44081809e17d413a8081019e03cc8db8b7d061e2f82079cc170be230342b3907317de2f842bf807901e228fc60240f19ed217547ca40cf8be2013c2fa8275019e30340538c5917dd033e3098611009e020460b85f10bee1dc431b876b0bea09d48398bef20f62f8417c85bc81031f0c027c04f01021ffc0278081109220642fe87750dae033c418917f1f7204ac2b286030532449c3b886370f221e3c0788859249a37f424c82fa81e3013c04088191092033c2fa827501e5033e02780811092206407888590ffe08542b08fd110aa493406788530afa28fc76188510782212a078c04f01021ffc0278081019e214c1e7884c819f17f43b587410e56158c259917305f239fc4264081819e17f43ba86d7009e03c446880811f7245fc8838f508103013c04080f111d5033e06780f18102013c30185f504ea04f42fe87750dae03c4079932f044a041c05381610532083c8bf91271d920a7480185f5077a213a0b0ca5f16fa085431e8fd1003a296c2918a4f00b601446ae410781e203cc99785fd0ee218dc301907302c20a643f39127199a2a740838b4e82c308942fe87750dae1dc431b876b0e5617d43d08a5f14b2294c10a863d069e45cc8ba94611fa214ec1ab8ae30b120cec76340f381e615945bb83cf14a103ce30180f30c0641cc0b082990fce449c66681fd164505867fa8a5081e3180c4d082990aca449c0788463225a17f43b5872b20e627244e1917322ea11a423382f9138226fc4e389c516fa15dc1ea8d44827b020402785f504ea26f45268565027a2c1c11285fd0fce08443b88b011d923f4431b80a71606073c2d1413d937a29342b286030fce2c04079c57515be2b8c7ec912681e317f43ba86d70ee218dc4e78ccb134102062fa8275010203cc85e80f1236d03ce09e8081009e17d413a8161169a23440bc80f282c317d413a804f010204f40bc860302c22e5c8938563122505e679c902882c315e409e85fd0eea1b5c040804f0bea09d423981551ea23ce481482c71b0a2342079c5fd0eea1b5c3b8863701e6246209ec081019f013c48340818bea09d4040857d014e46dc5be830b147e10e2040c081009e17d413a80cf02c22d3409e907302f228fc2bf8b2282f317f43b587410e061cac2fa84b322e60be485e8e7f017a2ca458e924d1dda0ee461f8b1e827b17d413a8a63027905862fa82750af228fc3de813d0ac63fd4591413d8bfa1dcc392876b0e06180c09e8ccd16622d0c89386eb052a1204577817925263e9c59e413d8bfa1dac3a0872b0c0612cc8b982f91e7239fc5bf9127052a2b9a067c5fd0ed61d0439589c90ac612cc8b982f91cfe2702040c04f0bea09d40408b01236e2df41878afa810312cc2b185fd0ed61cac3a0917305f22322027c0cf0102013c0b08803102615842f885f70eea1b5c3b886371c161fec3fe85a3223e45fa027c081009e033c2f885f70ee218dc2fa8275057a)) (q (ReplayFast.packedGroup 6 0x9b40c48df7119e06040e3800507264e520c0d04d07a2162a071c27300f614ec01f849504da10a414081810492179411b81fd0596039c8d183251bee0edc6b98e8f1c423ac46f08ee702b203ac07141fd864a0b5c0c48fab1bee0edc6b98e8f1c42108c7354181807e10a4140827300f614ec136920d02ef0c9416b81891f8637dc1db8d731c4239ac076882080f700fc0fe807b050200fc1368181049241d42f285e3046e10440bb446b9bee21f2208c15323f209cc29b826d05ae06247d584110c2e20d420c84ac882347e430c85c10946141c213418180f60a0401f826d082206040bbc46b0ffe071c19282b9031237dc0bb446b8ada34720c0c243030234742b683d9261e070c42980ab233e1234235458b90a64c3c0e1848d015611aa0bbc3b71ae63a3c76581771d7d10461398537167600fa03dc429007f09cc01f807b02d318a421c407b80f60924139803f0e2210e2058c399210a35d203dc07b04e63f3203dc273087200fc139807b05964c2c04b853b119101ee01f847901a6458c1f4824304e60b5c985853b1ff21edc799922700760ac405887cd1b5e01ea058c571038a37dc0b480b1016b0bc46ba40b1872621f203dc3e901a6458c12187b7244e37dc2b887cd11020e4c8098d74807f09cc136807b049241d42f285e3046e08d421c8043007600fc16580e7012e06240e780b5011210246c986190382364c0588858816b104430b80b4839f14ec6fb88ff1af63ba46f38e271fbe3aca05ac5c50b16170201fc27300f610e401f8043816a073a01fc07b049209b411a818904e610e42f180430812186401f8df70a6e14ec41a85ab883245ea01fc07b049209cc21c8043081241d401d82d7046e3eac11a82b9007e14dc2d583db11fe35ec7488e6f1c4e00ac0a245aba3d6456443f403f84e610e4021826d00f600ec12482d71f0608dc7d5823503120ae448b803f0b560f6c29d88ff1af639bc6e18e3f11fa3fb22d5c07b04e610e41368249046a062420486190bc602c42ca8516816320d42d580b0808701ec124823705ae3eac1368235031209cc21c85e50822185c4788df70a6e14ec48b883b008523c6139843900f609242f284110c2e09b483a803b05ae08dc7d5823503120ae44788917004e010c41d83db0a7623fc6bd8e6f028a389a41dcb5b011a1704283883a922f092411b8fab117e42b2478c03b0a6e23c41ed88ff1af63bbc7378e27005a051247fca0f0782285a47ecd7b1b9a39ba478c5370c2e171404681f10b7e071442648bf9a720d0441dc61b114d01ee139824300f60b2c04b84391f9a458c06988bf109220ec1598538917f458c45f88c980761884460c4191ae922fe1598536914b3dbc3ca407b848609cc21c8fcd07d2102c8b180d3114a023403d900523d61edc29d803b297e35d2452c2730872034c8b1840b07d23f3412187b7081e489c42488a507b600ec6ba88a985e23dba452c43907d20b5c8438d931bee26a400281c5218e333a44ace6b1ae603b4710488190a621fe0e0887d800a233a207c5390a6e44b4207883a90ef03c47d4487588f611f419248599bee213242bd3dd1a61215679282ad18ad214e119884f863e4c3a41dc83b0aea4ba241dc57509e6178c263883a909b00144d4484982be034c102424f9a62093c6a8483b8f9a092234dce571c8e1a6c72848319062225241cd40908aa4fb241ac5ab290d207e73d89fc8b77207c6a744d9861a00ea0f6c5bb09b1037610f857923960374044809703da3f942e0483187822272412cdfb1c0a07546d248238a1e4a2c7f4451d8312147240fcea506963aa2401c3db1ae91ffe0e48d98830306040468d928fe7010450147f19cd638f46e08fed1ae51fbe742834b1d11080e0fd82031ab51f460be8c248f9f3c946c747a58042007406a407f80fe15f43d286188f870104398444b817a090c22547bd9e7e1bfa3d2d335007e0e540458c5b201d0c3e2bd830f236905860b08d6889db13b41ed47a38466373a3d0c4a707a216023cacd7500751e4e0ea8d1a8f2327fc8dc89d48f1f38948f0478d8082092a3c5cd7d1aee15046ab4783878212623a4c58101160e6a260cee31ada0d3476e430d9a66130476d8d6a81e3103418680f08dcf3b9477085411d791b068bb824a8d5309cc9bf88b28cdf178c17b45d98bc6133426787cd048d16f6108859f82e20ec22c7c2ff257a45d22aec1ad1575155623389808a3f026426cc09705b1130676c83471ac912669d885a8866f12e42c28336891317ac244445d88ba10cc4ce448f8c36511a22ec94108ba2672239c0410b4a008406a445d933610b44b88953086211744c383f7131d117621882731e1e17b419c844f08ba15a447f445d9e4a261c47288ff125a0f043039356889f46dc21fcf4f04950ff62f6875d0e5e0bfc26e85d921c50fde3738839250d0eb6820858507590fb624887ee87ab31d42328c7e879f29ac2338a68877b237423388da87471e0c4b6439fa9ca1b7a1ced35d17a90dae529846914ad0d3e99b8b20867740a4483433992e211a44c3431b98d611a464043178e06136218ac5791dbd0c2e1ef82fa86070f7c62842ab9dda486c05e82f905550bee2f485f70ed612cc301875f044e4f3a163c5231845041e08382950f9d0af614f92c127b50a966308bf908ce33120e7c3ed24060c8c856417992ae) (ReplayFast.packedGroup 6 0x2154887400d8872001c00184791fee00fc078908508f20914314800d0a3e0e641cd857f0ae21d247d640f1868217640ae9178807f000c00384791fee00fc29c80030c5200ec078851f1ae900fe23c8ff7048a18a429d8f9c800f4f4c01f8125000d05a6283861c824b000c20c8601085a092c7f9801d2462187203fc65d032a114c7004007800600fc216800707b60a0421f8189024a01fc186881e80ff000c216843f0c0214d48db824b0a1e09142f28f390502071c0c483db01c610b47f9801d0c0214d4287837f061a27f4613807f229d049612285e30bca10b4140824b0a3a04941698f8101b9049612582450bca038e04a8f811166037630d842681b714e41ed88ff1d823bdc06d8efa807f00fc21c406b806201aa06dc541142901ce1228e8b046a062201fc0030496001c06d85390006032c01f824516ca212201fc00701b614e400183db00e608d401d87cd007e0b9426040db8006092c001824501a650fc16a90c1046e039c45f403f8a72032c2068849007d01ce0018244800f000c1258003000e4b44300852b03da10b412285e300e64fe4501407380060c9426c400d8f1a4092003c22327a6000ca1f800305a6001c21c82d9001a0fa404b808900e61064178861d22f6179c2c982351bfe0374001824b081e4194426407387d2109c30d85c30b8215d441a85d90a6d00367c08f78800f3c3c001c007001a487478980030852054403983972446090c1f240738006001c006847d1fee09cc90e853b1e2a41343d0926308321e52006c00704e6038c03940078006001c16782c9001a036c11e8f4326ca049423b8a3f1ce615bc04c81c324c61f14209848d023e4532092c003024a003206dc003000e0034167826d013201cc9318477147e104c2b780db023f031c066824320aa179a006c007059e000c0068875064a0344331400d800e000c039800d011640b2006c003000e01cc11180c7019a090c10e8a3f013216049318fe32899001e001826d000e00340b4815108ee28fc274856f02ee036e06d811e82ef10a412193a1273905a60038003024b09cc11e8438801b001c001826d001a01cc0a88477147e047c2b780dba0ea09246e490a680e7000c9a28273087100360018007001a4d1413980c7019a090c102905509e614e430b87b7087201cc209926280e7000c0a88243018e033413985391a56327c0ea400da68a09cc8ff912c800f000c139826d000e21d41929411001a05a40bb81e5024a0b2c073803b0a760c9421480d10492073c92b80db1f3a01cc812412583ca05a401d8003000e21d41929411085200340688fcf024a047c039832905ca09b493682730a76000c06882491f3a229c0c690a9039d07960f281690006001c1928581202907960018007064a07942b9901483cb05dc001800710ea0c94068933d04920fbc2f1832507d2504469b86bf1dd505de0018007268e0c920b4c003000e21d41929411085203441289087267a1a94088400d81a2023404b8124800f000c13993450872001c0a89170800f000c1399345087211dc0a884a7001a05a40f28581291a09cc00193450872129c0b481e508ee001c0a8826d02ee008c1bf9021011a46420f2c47702a215240ea92af023d075606385dc82d309cc00193450872000c0a891be801b09cc001934507b210e2003c5b50a75000e0068003000e0b24139900301c73f3421c87110491001e0018273082248740b44003800e0284001800d059209cc1c940a1881a4f22003c1fd00060034164827302be13c426484c70f9a0e0a001c00d08220c94214840907a2186413682cf1f9e062420681fd059241d401d80a103ce07942b98807000649b420d841d1c6635fc98f80071bca03bc0c040a188220c9420690751f9e00340e0915904da0b3c0c481fd0592201c80d8002800f34a46bd8d231a6a35e405080068007000c0a28d4b01c607546ac4411801a0b240fe84111191108e1db88950fe1104604c800c87a316e41ed424f92be258c47989670e2a242a0fec273001a0b240fe824f0727010c1c1424f801a0b2413981fd0486093c1c1d0030871093e153840e83fb003416482730a6e3dc429d41978a063dba0c0ce6f069639b20a2d1c31bad038e6b88d311a52348c6a0824f0c61000e00193dd1b5901fe3e88b0a80f71cd4012403f8a6e0f6c3ca400d807e01ec90e807b007e09b4006924f01c610a4124907502be0a042f1807f22b2071c0c4846a81c701ec006803f08524f249bb84f10bc2131c90682d71f860d0c2488426801b00fc0a9800d007e01ec13980e30a7209242f2823709860b5c7d580d70a0e1dfa06bc48f084d003603d8273007e038c29c84c308520a0413682432792143c2798f590c2e179c5018f6f07e20fcc2098417004e00f41c18853021e48340e384f70572062425683b9128e23cc24a8d19084a035c0a281971be201441a4814b0d5e00320a2c14503020d247348e670ece38b20c0c69b1ca206b450a40e38aea038c12485e50bc608dc8fc912d09e6170425184a9018a0b5c7d5842681c715d421493c909e6178426391f9225a170425184a924620b5c7e1842680f700fc139826d00f614ec071904d1e263c542148281030241d401d81c7241a11d40c48df7119e00141cb8393118212b20c0c03f02a6090c01f8429050209cc03d853b01c63c54789904d08ea))) (q (q (ReplayFast.packedGroup 6 0x1e04213842f05e1074e1f4842b1c8503c6078814319d6074c678437985a61e241bc8b5881e3233407888c68bbb106c1ad45d9a49e40dc0b644a5894a0d6a2dcc5b917c917568f58579023607c22dcc8af2676383c5c782950dfe1c141f38c6e8b6b0a5436c458b8c0e180c5e0455d856e1e7a2aac871119a211c42d8883222e232a2a9c2951261152e1c98aac86f318543c486d7241629dc14f8a60860f15a464c42c58eea1b5c49f89850589078e0f18553073505fe124817f0bc60de418393aa83ff08cc83a906f022a07fa23bcbdd08ee2f5a2a0c6111992257a28fcd251ba234ec0758dee832320c4442402b80560642188c3110f990c8619091788a3b3ef496e92c507470b3489342ad9f7a00fc15683a28a2f050c47c45038bfa17a426842ad8bee0ab43b5872b212a33542338cb889fb13f44848177224d13f627e85cd0b9617bc45581e689fb17dc86f876b0e562c6c48490c5115504f609e85fc89d312c427e44d98c0e2e32235c5fd0bd204f622684d1027a11ac66b897308ce25fa268c76d0dfe1814303816f16c2335c53544c18b2e12b615b861e8957181c30289248953338c2b48ac8894718143038b828943443c88885ef15e112661f482430196034c210446d88da10ac36d448f9c3e0cd2246c6050baa100c5c844798c0e307a23bcbdf17b211d6258842288d723d423388f688b711a45d54453976211a45cd443f96c611a45af40db999218148138aae8087010c06d4425884a15a42b58c0e884b2a242b38a82884717a41ef91e68823050c366440f928a0fbe0a1898a87d74afc64b43e79dda31ea1e8c2950dde185436786c325850e663da8cba872f4b5c1ea439385324e621c1d28912610ca636c86ef24ba330a191cf6f1ae90b5e10994e6813f027c570856715ad05160a288571a510b4e16b82d2839f15ac2b38ace800f001c0e789008087010c2b3884086430c8c722412b864204aa0f6cd3d03da397216cc4ab15310b5e14b829916d90b56661846719b90a36147828d022e152a169ca77052a2a2a132ccc10aba2e7212bc5e50cdd09460a182648407080c1288cf882bb134412b815c859f07bc08d8618859b12841f342518ace3262102c20504a232da136c55512e904f609e893684a30bfc646420585fe31ba101c567191907f625881e683db0d2472f41e78bd64ab20f2d1e1218a33f20acc5f702b21dac30686050c0e43745d041d58c0a181c5d441d3a18a33920e7c5690ace23ea0bbc6050c0e2e820b7c6050c0e2e9a0b0ccff277233e20acc5f7221e1dac395815882bb0de4800415998ae43145e44153976a0a5c56940f1a18a2312074cd6d1cc603b470e40dd81ba15a42b38aa481bb322c2b58aaa81b7010c422409f8ad215ac67c407f854a329481d8c5e808715a42b588c2800f15a42b589908007000c00380870d8245dc02d826d205a41d41248019003a02442f280e7001250643bf84911626109c1a18507004f0014479401ba2ee0922003c00300fe09b4139936b22ee016c04780910126092400d8019003a062407385e50bc6001c16b80270aea13ca013c0270a6e0d0c06e85c2804f1654a22917a800f01fc001917720ea021c04882490bca00241398007008610e2004c1e903e215cca72400784da09cc001917720ea00ec29d8249010e0244047805b00323dec81185e30bca039c00d8189004e0074049936b0382001416b809f068610e421387112016186c85a838501b603c400388310012054c0c98e4901d237620a9ce4f01d23772004ce3b1d7636ec76780091da9027e29d85171b36186c22d8d2f08720fec46780f102a605640c98e491bb2027c74941599c9e377475a809f892e027a0a9ce591da6125c47c40f19da23acc0c98e9080ff1b0400140079c420d1c7114003a7a6001c03f80031f2611dc0a880e381324e5203fc00700fe000c3e4407f800e000c3dc80e3000e000c5be84c71e5a1fdc00380030efa000c03f824a81b30f04594407f81c6054c003800316fa008c0e08f110c02148479693f3098e179c00e8021014e208c04a85990046070411383db00060b6c00388b3053a3e040e9861d0116429c1c092dd090210646c3807f0586309c3c8914f1cee1b9c1f58159032a05bc7158b0b110a080c06c407fa5ba0e042cc931d0046070410383db00fe1e0c0788a1702ba014441886e682bb1e2c7c78d0121aa2aaa078ccfb148a2d5c0788adc80ff16ec0ae86e7106223fc03f81610cf105766738a3302fa2d1a0a9c0070006038c053843881c7001c00187b90006054c07186010871038e07180070a7605348444153800e000c83940e3800e000c3dc80e281e305f48a240e38006001c12285e5049603345be9073087218048d185351a720d0407140d785fe3192006cb2f1686163c5a34007a7a6001c001800d02a60b62039c23701cd003600182450bc617941258f39000e0ae4045800d178e0b3404c84290efe12445898f81272a280c3f984270c2e007491891b500e6108a006d003000f000c804800d000e000c06b842d087e091411b85e525a2088c84482d302ba03c471740d780060034216843f0006035c003857b2369035e001800d22aa003400180d682d30f042b3849881af180412285e50bc608dc35480e701ae10640b4400da7a600320aec3d301120e6a092cef3126103c630d80f8807f) (ReplayFast.packedGroup 6 0x3f40b083030676116423f83ef0c3239cc2af84a117923c9442984ab920a0a5c47544a19f7a257489344598b32518a1f7c0fd02c20c0c19d8c1d186a25742f4847f1ce62c3c37f436f94363da4513433b800615bc262861908fe0fc42f38235046e457428743038856000a0b0c42f000503f607e81610982013c4cf416182c225140b0830301fa130435f80e106de51b419d88e886df10ac13a81550a76398c1f788148677085439a430382c20c0c4a2433784222a2a181c161060603f419b833b0d8e0af422c433b82c2259a19bc16111d10c0e26080fc82c303f4260804e81fb03f44cf80fd05ae12ac18186a906de172c19b8c1116da305458489fb0bd6159c30384b10be608a479181610a1212845ff83df17e50cde07e84ab06061aa42e5836f0afe0b5c19d858b0d7e24c447483370bd626743ae86230b0a1c9c5aa45cba8da11b4989436f831a0af219dc3030d5203f428488492626264c2b388e9042a128439a430381fa259a0c6c0810a72252a07ec5e9009e03f43d0818d0a122124250833b18262c1c5b58c0f17fa2fc42f78f6b09620c0a19dc9190be217dc3b486b3125e508c4cb418d81fa2592097c841169d03f602784ab01c21e8407e836f0a12212433c93070a661284339812f06762c5a097c04f0be23c2c49f910f0ee2312439d86ad0b0604bc0c682752291128642485330b950dbe49a80fd8f42038402785e906de142442485330942172c4b4863d224e312407e924706760a541ef85f11e1624ac3b5876909621c0c31982f3080518f6302860715d6063c3ff45cb87d210ac13a93f30d823a2a250c2150c22159c5a585f70eea1b5c15f8929053e244a1b7c7a1042a038402784a112ba21343da8de9224e172c251836f0d9112863d080e1009e12ac1f4846d27e6211445985330f6a18f419d8df909422baa31ec63d0fff18143038d0b02fa2e8a3dac5671d6e321c7148b228f43038402788d9109214cc13a815528fa398a31ec5f11bd2443a318c56717b912ae255804f133e12ac027932311d218c460a87b5151518c6255804f08b223a2255c4ab133e12ac4a280e1095623a43d0850912060844989863d0e6a038425588e90f421424481821103aa4c4c31e83210c611e8625589668c7b15a448144ab8956239c4a189190be217dc3b487750d661b5c3ff917f053e24ba255c0e1089a220c255846d0a12257445f860716ba089413a87a08957220c0708225089a12ac461912712d24c1c215832104ea14dc31e48c3910615a4475844d1e161dd436b88ef042a0afc14f88ec917f1e4489348b387aa242ca338e291269229e2e685ef1696079c0b88a5a9107038446788a708da2c442b48882914f229c45983bc914f113407088cf0ad2229c30385e90dff1bfc3b691111ed6272a459c0e108560c8413a815528fa14dc7314321898a0c846c5842b0a71229ea3389db09431814250489d8ed21dd435986d70ffe45fc5f1422f8bd217c42fb8963045e1daa44ac5232871056e0ad85231871220e22691270c0e234a440c44d0956449a43fc58b1c2a2512438c4b310b705c40f348598422168c68690e490af1c344754855896612e451c484f909e2b9a429cf0b25b2224a427c5f70ee21cec5c4889317191c9e37787630d9e1cdc7d192c30ecd0af613a844e82c317ac35f86ef0dfe1ad436787370e4e1d9c15e8160866f0cdc5dc46a5a87a063219bccf719f233cc5a886a5066d0fe625993d907f12136287924f06be14e2179c0bd05e5212678f850e908b493c29c8275026121062b38b2890770554a3e8e30907333245c648358b261eee1eb87ba855b05c42b582ac906317a47de89690bee1dac3b8876d0e061cec41a910f0f7a312c5e48f251dda20c241ad3331dda4902418c4b90759208e3038603204e2e623dac7b51831207e2b7818d10724d02403c5f70ed21acc3ff8791221e1e8433c47ff951229d456d942314bd189e62b8627224d1fde7248e0301da352a3f8c18f1bed1f4664987b5842216142d187510ea61d04396835111262bda3d0c2151a1d1e46532856914a2299c7148a7a8b6b16d450b478ba0aa2f2a3c1c94508b3240c10784588efb539c488455b809e307452389fb137251b42b2855a8ecf013c5848c151836224c60c44599262246c22c899c8e9315d427992991b39156e5238a2513a2279c0d685ed0ab51cd64ba8931123617b4a27471584221b22183c30715591c462b4889c8c4f34244c1439792ce0e5c4af45b58ad226a22a9c627144507d636c81f5198108fe3bf8491047d12a602481d50b6a304216bc55312890b560f282d508ce2d045d482d717fd073e0e784a88e0b1c842c28984872715a41c946e78782169e24d938d0b4d1afe937856324e903c6169809f0dfe1c9c35f82d3013e03c216bcac7222e336a0f2cb9d16722fcc55d8cc304ca0b5a0b0c1e502c11b6e2bb83851ec51a963528c108d7f304460a90c518351abe707809f089a0754136899f1326266498d86fe8d53413461640f18eba1cbc07883788d132ec4603829f1691081610286888d4b2ee414f8b508d37304467b8bb916a243c456b46798c0a181c5b0466f84ae43022adc5531a8e1d8a1bec37d0ab5198e95981028b6b334c5dc8cb707be16d2318c6310bd6264a318c553102a1bbc1f793248c53007c427454f8bc21dfc80184910a9e)) (q (ReplayFast.packedGroup 6 0x24407380e881f300fc53180e100ee01240ea8275098a3cb42b780631092089418382d32832155c6378aad0b0617b407c885918362d6498040f9860e29242a589fa80ef09d401f86a500ee03e4299812f08fa15c4092822520ca021c7e98e64825f00fc07080f900ee298c25182750d4a14cc0978149044e138a0a4d2dd02922bec2f88476829311e45739149171104be7568149192205f409741498f6a18c207cc07704ea00fc0708a6300c6212496e80f9059a140a07cd2dd044a18443c88b290bfa17c43b9889d100e1c9414e86890e2218845f18c6d09021baa03bc03f01c2298c03b8fff01f1049603c8b7d0046008400e83f30ff2026400440f9a5ba3a0c4f5847913ad01de2f4803f01c2298c13a8063109216d496e80770c1a13442fe40778b6a27ac4a4912680e705745be4063826214e480c403f807e01cc1f884931c3e45ec03b800302921dbc74a80631eed01de5ea8073807e03e42ca80730006088c29393d680e700fc07c8b3b0b2a01dc03983cb087103e60b7800300ee00fc0b0876f04460f5c0d88fbd02fe093c85180f90b0609840928999132612c4196412594ee2ef44f38af71772049435642619f7a09845b9827b057a0bcc15682971e7e12ac79288f70be208a436442ad9f7a25a488782ad114d0bce5a5896d18ae3da215ecb0f057909ee13d88de855b3ef44b485f116e6443a13dcfbd05e60ab45a2827b14ad0ab67de82f30be208a41568acb157a11d455842ad8be20ab2179cb4b194e337c6628b4319c212e41148422857b3ef44b488d111ca17c415e8563221d0af650289b084c325a4130892d0bfa1dc439d82bd0fce24a215eca4b14e21ab4537427b8bde0ab2130c9e1161e14ea127c03f02de088c00183d703621dbc03b816108fe47ac12788d8836315b4870416f80ee05bc7de804f05ae09b44ba80e1126226640d882bd1326260448d899d07be08a42f98563226d06c602787830ab505fe14081c882df06bc01f4077860601da092d09324b503f641a833480ef00fc9858073807e06bc0278966807f03f4001807702c201cc2158c37007e267c8a1817f1326181c4b482b902b211740b781250ace23a44388902807f05fc30380fd000601dc0b08073085630dc4b4803f0006450c0ac816f169a06c201fc17f01fa000c03b816100e610ac61b82290be2181c001842b12d2450c70781590bee05bc3b5876d20ce1bbc3de803f0c4e0a5c68b88f709b6108a0bfc93101fa000c03b816100e610ac61b91431c1e05fa0d8c4ab224d05fe0018161085625a48a181590bfa3ef43b5816f20ce234c0bf84ab0ddd05fe4b490670f9e3ef42f8810d0bf2189a0b7c57f043a142a086ca7314d629bc1858a6880ef03f40b0818f00e613640868003085601dc4cf816f0bd217f43b587690d6624bc19d8533132e239c4b98919131225fc4c885ef04f60c5c7b4407781fa05840c7807309b20434001842b04c214cc362844f0c46181c21589690bfa06c43b5870305e617f43b486b30c0e10ac4b485f1045218cc35485fd0ed21acc11485f128061dac3818607085625a41a286730ace332468b870d04f60c0417e81df132a2f244bd8eed084602f405f84b709b618b4327806702fe01dc6d9426181fa000c039842b09b20ae41308fbd062513662848458836317f43b5877109b2244c48a81b110ad136630385f1045218cc42984d9131a1b2625984228d8b25a470781d5126226644c984b10ace25d44c088e912360f7c11485f30a1a3c8c35a827a85e7244c48789151dda17bc25882f28d532034407827b199119ce4c689790f2e18f6776921b084600d405f8fa08c672384471847511b9188e4b493590bee4d643038769121a1acc4b688db12de159c13d910e889f248c0c785fd0ed624ac49488d3124a241438185ef09621ffc1f7ceed05e70bcc211433b81fa0584001807308562c641f7896904c23ef40e4833b133e17a42fe876b1336113c480856518961bba227c44f1f2e1456164879e86773ef4001842b05720c4e189845d126226642c284b9065b2604474891b12ea0f7c11485f302fa17b43624313800610ac2bd83130bfa1dac3b887030e760cb419d82ab09b325ec429890e86770aac46e432d91b625bc449890c862717f43b5870312e20aac4be426181fa000c03983130a1d01ce0398966845f0cb4124415980060cfc26585972866098430f407389b203f40ac8003067e01cc28a8f9d02ea0dfc19d822f092630c219dc2811e1901ce07e800302b20cfc11783f10926518c213807321fd08be26c80fd02c20cec23f86191242242c303855f12ba17c4887829712b2256c1ef88f30ae608bc4af45cb87be2e0a0acc15912cd136618180fc82b3056447385fd0ed21acc5c684d90926188414e89190eee265a26cc33b01fa05841818159171a17f43b486b309b2239c0c7847f021a18642af891912ba14cc5e8827b132d056619d81590926518c3108583053a23642e5890b1e161da4359877712c1172e5738b871e161dc439d86ad1711056607e833b0a660c0c0b0847f0c3204340c788d90abe128c4ae8bd102b215cc48585f11e161da435985cb04f625822e5c84f171505662558c570be241440ac427b82fa1ddc13d8e388a77276c4ef89a30c0a1d5a19dc96701fa000c1f782c706762592250cb1522210fbe18182808677) (q (ReplayFast.packedGroup 6 0xa5ca0187ad157e030455941258bfa1dac3878703176e2e845ca8a6f0e2a160c30e8481029a3f1207ec5e913be26c414b86ee806f09fc7a44035803a000c01f80fd006a3dc42ca852726ea30841eb83f50b860b24123403581e200fc00e803501fa0c0c96e8003067e04349228381024a3ef401b8ae7164e17f4893876b052e1cac3819173163a0be45288b1f07be3bb49e780bd1f3a095c86080bf86ce36aa01bc149006a03f408685f10bee1dcc39287690d661dc431b876b0e823ef400e80f1007e0c0c0928381248a000c19f92dd09ee0d1401b907b06020bf40ab8159045205eca0180bf04561ebc17d816b07ba0f7c1ff83e1234631e431580170dc61bd48198fa50b065014a2c837107ea378a05fc5f70ed61c3c64a8c770fba226c2fd83df084602fc25b815d002e3d1422386f5077e0dca0accb8b06162e0a0abca150616283201bc5f10bee1dac92285e914162e043e98c630faa31ac259822b25ea143401b816b07c505260788b2101e203f400e80350606043409285f11f7a2e141148c6518e21b24640412580060d140bb85fd0ed61c0c59185f118ce2e1c3ec8c730fae225c6448229018317ec90d8423018202fc25f410d82b2007207ec035003a000c01f8125021a03f40a48b2716461f9c25d8a50829300fc00e812504464cb414e800301fa3ef401a810d01e203e496e85f10bee1dac395814902ae17c42fb87690d661dac11487770e1a06c463a86c9191d06c625d8ab482af2e2ca2184bb014905262f885f70ed21acc5c38777190d043601a80f101f227042f889d704520074001812525ba00fc07e85f70ed6181c0a4870d021a12ec4d54149943e28a451d88550845049607c801d01e200d409284a302922c8c58e8bcf0bfa1dac3818b25163e12c41f741498be2128c96e8003068a17dc3b587710ed21dcc39587030e1e1cec35987250292055c114817b28061a740ef8c7f18d2226463a84231dda486c1ef84b302df12dc25a80c1017e18b4379815d1e8a5324223415d890a120c7c5415780060d1415c8b8d10722e145c48b8102fa496c3568fb505fa13fc14d9405202105263b486b30ed61c0c2f884a3170e08a4a018c67190e1f64639863d112d049625189d7138208a42f88a11141604365098475141903e6181801c814b0f3c0864035803a000c01f8035112a130c291823d01d219b40ad931d1f7a179c1778b7d02c24b7405285fd0ed61c0c07c81250be22bd46db4125a5ba4c749478aaa81f304945cd40a5803a000c01a84c30a4600fc44a815b0bce0bbc0b093750b062df433680e9263a08f405280f9029236dc14b8a5082934b742f88f0b0e2a1dac3818a9f024b112c12440f995ce17c438a8a66814b4b747de89d7024a17c44dd8db6806b0074001803f006a02942be8619013a03cc0988f61023614544a840a5806a03c401f801d06064b7405280e9263a03e40a48adb16a60a5c25041498bde052414b8af515ba2ae48868ac482934c747de92dd221d03e607480a5171903a600185750a5a2f3427d40a59f7a4b742cd931d014a0384074859b263a4b7407c8a5110a62aa207cc5ef223503860ab85d7134226ac4d6910d136902964eb8b8915ce214c5c5403581e200fc00e8303103e018c0528003068a03e40a4815d006a4b740708a5115423c2c3b587030ade0aaa070c60701c1029601f801d00060d140788303103e018c07c814902ba00d49ac92dd22362a7a01ad2dd02de06c45948c91045217c40b7817d1ed61dac3b486b304aa500c38185f125ba17a463c87df014a0f7c776921b0a1a00d47d041b18bd215a453285ef14a21e9c3d48aa1045205f478583df0ed61da487387030a1a1acc2008255006a02947d0416f98da15a454f415d97124b745c085cb1ed61dac381840105f2143a031c4c5000620d4031809d01e6143c1218f3722b9055e4d98b67139505264eb8607000603e42da92dd224e0a5c4d4412f8b06055a092d28f135103e629693a681e3058400e40e9a24e0a5c55340e1852e449a053d28f156d01de37786b5284501ce5de925b14ed008e08386ef0c0a181c5cf402193ea27c44f689d3134a17bc1bb401d80ee347c039803f009e01dc7fa801d07d609d48398fbd17ca2e3c50c82951c1e22bc37786b51656508c649401d807e09d403b90730aea28fc5be8023004200743c5843880ef01cc7de803f009e09d403b8a6301d2029c70780e1009204bc35f855505a61a6c07880f9183227ec4388a8a81f3050c1bc40f199de2b444388a36814f00fc5318275243a029a074c03f00ee298c039804f04ea03a4070843916fa0cfc26680f107e60e041af82f681e3133417785e71f3a0cf417282051db903a601f807714c609d407080a796fa008c163843880ef00fc039804f1f7a09d435280770a661afc68a80e9014e03e4024812501e204be5be83f3073d03c613a85331a2a0894a1080f0824b290c4e889e713f628945168a4704520a5462240f984ea21da074c27500ee01cc02785331a2a1afc053931517ca286464c8215171e4a2414f8b2a814f01cc6164077807e09d403b830f16f901de039803f04ea029c027806303ca17b4169855526460b547de8a1901c21bbc39b876706f2050c6424073835e130401f827500ee03e4074812500e503a6299827517ca326444f8a19042a3b245be8021012a) (ReplayFast.packedGroup 6 0x10bc0e09177068603dc94080d5007a21f20b7c23122f2032c0698fe282d70c840a74103802e08c408140e584d6039401241618ae6153c253832282bb264c4a281d512d21134a3c890282b7001c357896909f9055e2499463231a04247bb40b587b602d2079c5b101e504f614e813c829315ec0ab413d9c1e04f413681488263132c09885e682b315f40abc4c30fe613ca0a9c38317c905460f581e90afa00f448e414f898a1fcc2874149933e21fc481413f810e02440f4408181a6032c00b8231031a415404083330d8e101a05cc57b017213ba098d43308a2448a097caad1926325c50c8be5207e2e3a092c3bd224e23a2091cde9224d0436175822e8207406c13540fd9bee236207cc01727ee42f200bc01701f203f408182b1043a4cb2081d2a3002d03f607e80f9002e08cc79c827502c20ac40b6828d0c3d03e600b80f909264a3495140f9802e03f407c92a281fb41d400b40f984660c7c7a040f7844a3f52079c5af013503c62c985bf0b820f5c29b40e99c26306c070ce13066d03067ff816c817f0a640ed81a722fd02e693d8538814b1ca48f0407f810e022c6fb406d8466090414940639aea0da401d403f851e08643104017802e01b42848493007e3fd408180630006187419f859880db005c01f807f014a01b2053cc6b12ee319a052c03f002e15cc8de407f807e005c03f81b500d902762348a9e80ff01fc01f801708e218642a4858080ff00fc00b84710c3215bc036d0a50926198a031c03f073a005a00ec56f2379005e00e803f002e3d240a6806f0222031c9114037937229243f68a42806b4c8c5128abb19820a5c4384017803a000c01a807f062a00fc00e80f1006a005c01b807f06062e3c03183eb262a000c50c8c6f0fc21f8c63d8c99190a323464b889f07be360c17c830105fa1f241c080a5279e1c7c3a880a70172160c30e861f09020b24223806d013902e6259878f1eae1bb42d1816b077e082c07b40a7867e13dc0e5834506da029c30e861f09020b24165849b093a01b41dc813f013602e42c483b50b3a48e46dc40b98b46082c81783671b8d029e2c185a30b42081c10580a70c364cb2053c3b9040e0cfc0e583450c420b2c036809b06ce029c77a86691b89029e24280b9205e36c2052c33f046a08dc1218f9d04ae02fc012409d89661c4c39f93ad0a8d01fe01f801d002e03c401a803700c6000c03f8a19013a15e410f8c931656323464b83f90b061eea04eca19171e383c0ea8c93165631ec64c8c6f192e45f42c2817d04524e0203fc00301a211ec9018309208d018e001809d01e604c481b80cd285e0cca01bc10d007e007401a8573202a00dc707801703aa28645c78c93165631ec6378c8d096208a42f983df0bbe1d7c31d87370d3900de0018895103e018a01ac017155a00dc01a80f1002e28645c7931503aa0a5c9988c8d10e2325a01bc017155a0074001801701e200fc181803501d200dc261815b0bce0f74998931503aa2e3c14b8c6f274a1b6203ac7410dde17b42e48cc104ca151201bca19155a326499887d1192d00d624780f1002e00dc0868307006900de00b8b2b002e2ab400b8c99002e00741818a1900ea0a5c63782110bda01d4114801701e2131418380370c2e4c540ea875d0ec618dc7d1812f0b4501d600b8b8e806f03c400b86190abe15bc086803594324c540ea8b8f191a2ab414b817103fa324a00bc01d007e00d423e8f7f1f7a3c447fa8f2920ce3c9c0018037002e01fc05280f90f8217f4893876b0e561c0c05380c1052e2cdc52e8a5514a602f48b983df05f24f3c11b8123067e01d41c5866e8183292ca218af2814f029c14b8a5b14ba295452985ef0615029e57885ef01c102964e789c7138a26ec2328cc880ff11f40a884350792053c93185fd045612043b587030e1e01fc0b889c31f8a271203fca551f8a294a00bc037003a00fc01a847d1efe3ef47888ff51e52419c00180f101820c0c03f80a5014e12cc11484f70be2419c2f483450bfa08ac3b587710ed21dcc0b8817302d61cac3a0850d0c6e1acc3928a9b22e61ebc1ee82e128060f8c8d18aaf157a2b141ff83e10c56005c19f86e30dea40cc7d28583280a51641b883f52532378a053c2290be2317c053910f0bee0a5c3b58769159a2b0c42187b30f621c0c38786b320f60f7c776842302f605ba052c07f0be2419c07e90670886029207ecc5f17322ebc4368ba5177e29cc2fb85fb04221c540b887710b061a5430e81a1090203bc831407f8be23ef483385e90bee1dac07e8229024a12cc286807f1356108c4d6407f8e823ef414b870d06de10f403f412598be1c344da40fd93b2278c4ed87cb061503060788037007e007401a8f111fea11f47bf8f290606030407e85f10bd217f43b587710ed21cac39d86b30d3a04940a484b328862b04286414998be1c3456c4125956a1f9c65c40fd818217c4070d0670bfa02943b581710e5608ac84a8bba818317c47de90670bee1dac35e8741018208a4070861300fe32941b78441050503064f289d913c2268c4f187cb0fd900de00e803f006a11f47bf8fbd1e223fd47949067000600dc5778a59052e03049869126818310d454e9126806f007401f803508fa3dfc7de8f111fea3ca483385e900060d142f8803706060a942fe876b0ed21c0c35980fd0dde31540a981250452))))) (q (q (q (ReplayFast.packedGroup 6 0x179c1ee80b508fa14cc04d93d3044a091482385fd0ed61dd439586a10e061b5c02180bb054a2a6c06181a300de0012061ca9b0c26030c0b8925b0d160e62061ca9b0c16184c4a780212416411409d80650bb502ee05e844b1dae449c303848c8087005c9e980070462092405e8245208e18443078425039e010c22581430aa63ee455c80db156502d600380170462411c70793d30136092405e80dd25ba128c05a82d3143200f425440b581ba0e8a058c6d91449026e00383ed002e001c6168a3f0462092406680c7048a3f8c05581110922026a055c6991e96373c7908a9481370b648c1407188963b5a01ec6d90eba32f484b8aba804f132c2248130800f001c00b9329046200f405580712012009c12f810b2562124c2884027800e005c9948231056a009a038d32726520ad411890d9004f009c135403da0ea001a013d29109264ad2003c017000e009c118900904b600e630f862108260dd2013c007002e01c401c8027167645ec2ca91eb092601fc23f862f04423e5a013c017007240249e990bd00e20a04013800700ea026c0e4813f007a0fc424980b0807b00e400b93d3004e01c485e800700ea026c21c803d067e08c414081c902ea02d404c808b06d207bc2bf822e807b00f40388017000e00e49e990bd004e01d404d843904620a040e4900902ea140405a835f06ca02ec7e1841b0c4902ee10389691f7a383c135829d070a022c0f7839b0abe37a40618f2b128902d60388017000e00e49e990bd004e01d404d89691f7a0a040e480bd1c1e3e5c9228de902461dec38483e712b100f60388017000e00e49e990bd004e01d404d89691f7a0a040e480bd1c1e452ca2c8a0307ba160c01e81ef03d2157c2bf8207024637a4194409ba0120a04118900302fe3f0c11f80af007a07bc0f48617012a038a01cc071000e00e42ca8291167610e201cc07101f2007c0138007002e01d40e3803907e2124c804809b01631f947e18620807300e42f08007004e01d407c8071003e071c00b93d301363ef4707844d12d2419c3ae872f1102264c47489032886267204dc01727a6001c1189003047e1e04804403981f2005c0388a03007a00e4003802700ea4f4c11280b102aa026c21c833f079a13e428c40b1a0ce005c9e9813d200501fe9e1914a80eb132c2cb945880e3005c003823122f2133c0ba87cd01f1009e003801704620a9c01381590491009e00b8231000e4d7c1f882a725724f4c07c814f02924c742358966800f009c00380f9003e062a013c007002e08c49149178800f03e4013801f0f4a01c400b93d3000e01d448e84d50072010401e914b00fe0554058843907ae4ffa058c0f3278101fe00b800701f2009c0388075123a010401c801f0f4a135411883d900fe10bc452407f80ea10bc29b407581f2009c03880070aea01d40678f5b08721e9436d874909ce1fca03ac0f9004e1e940388007211a0dfc03a912d21b611fa03ac017003e07243d293d30efe400c24890090f0201d4405937080eb15d43d2852d24624f248fd8426804f01c400383e929ca1d0c00b93d308520554038800708da03e403a900926164b14013809102063f0c05880b500fe227c2078a191fba1fda05ac8d912be41441cb40b180ea02c2013c07100ea001c98580f911460fa4a728027016310ac29b40819cb2393c0c98e4880ff4b142268d8e80eb005c06580f880e3005c9e9800701f208c41c3856d0306164c70f829d0efe01c40a780f1040e0884707815d089a25a48778679127a23bc2b5912680e308c48bc84d30f99001e00380f900e201d400f807f123a00f4040857f2669020600b823101f201d400f80710f4a01fc26a92b1123a010400393d30392054461680d280ff001c03a807101f215f400f81c9152d01d60388017000e03e4040853308520fa411891790816103421594e522ee00ec05a857f1f2e02640584071802e03e411880712562124ca31854d211a3dda038c0070ae601fc03a807103dd01d603f8007002e4f4c80480f90932053c2998075087225a4707801f0ae608c41c380bd00e207c410380910132038417c80410fe60394257829d01760b5c4c9899f03aa43e42b384451e562fb205dc2f912d202f42fe876b0e561c0c05d8405248e13740bb86ee81c30da40f18f6e8177182430885fd12d2007c17c804101ca0a7487782c5127a3e7c4a1407f800e005c9e9900901f212640a7853300ea25a41188d950946034c03f80ba81a737a44b484a3087214cc7078207012202641b4841d04d60a74061820302a5030e4b4912721de15044a1407f80fe3a0c0918a1880eb126400f801704620e1c78a854f1b2a030c21781610075001e00b93d3089a03e4118800700ea419c06987a5003e247426a8039256203dc7de812481a7001c00b80750a664f4c112844d01f2093423683e9085210ac08794e502aa45dc07b947d11d220ec6a08e531c9e396472488d504fa07ec0e6867d233226ba03ac00708b203e400380d3002e4f4c6168439068a113405e89691f7a03f499188e9133e26744cc80e10b0a168c03a875081fb25a4440894d1061034e00b80cb846245e406580d320a9001e00b93d3044a03e4118838702d614cc0b781730872001c95884930b6e055c07e83592501001e00b93d312d2056c0038881132623a40b8890282e7007c29982250922) (ReplayFast.packedGroup 6 0x2de05b89f281e317ac2f68a1e81d3021c0d540e5a2ee4dac0af40e39b7a34841a58dbe81c3475c07683491c31037675283b31d55036e290860081af035c1078f6481af26c41098a3c81a7166430e40cb8ad243949d140c9819228742338a268193119429f40c3980e11a45f840bb93da11a44f840a7814e23e205bc9ed05fe27a205ac4171fd502c611c82af016d02ae2b383fc813b027455140a788d223d204fc9ed1dda27ba03dd34b00f5026e5f78469180901fe06387f880f72f9c2328be880f315ac42d4075a612237a039c60707a101be151800680a74e6c003404985722612021c0d718f900f62f080c9285500de5cf921b1725008e2c993ec804307dc15d8216802f17d400340158bc6131c2648b7a800f005c1188007002a008c0109329264e040401b81b3037201ea01bc2b5114205b2010c007004211f400a8017046200dc03c80f9018e033413c81211a56044201bc007002e00541188175007a03e406683f520621edc00b8015030e469423093c68043008400380f9018e03440244021806e001c25d8015000e03e41fa8017006e010c11881752062061ca2c858316fa3cdc9228fbd0dd2068c06680c70f6e0f7405e802300a64b749e9806f095200840fa406fa5ba17f43b587030e82112c053404384624e4c2be804280a7034423d823d00a6074c1594049800e008c00a8017046234ac1f892b1214a124c066918d0c4a1f9412e8f5e80874d7c26184f305d2477a01bc015000e005c1188175006e45ec2ca804307ea40c40c3807e8087005401b85951ee2005c1188007208e008c7af825b052210e201ec01727a6001c06390bc806f005c00a823102ea001c82380f907ea40c40c3803700ea07143744037830e08c409c86e91f7e143c0e24035a1fe405c0314023802e32740038023002a005c1188249018e03346958f1a8047005c0038a3f002a008c01a8231048a092406380cd006e04447a640378f5602aa01aca3f006a2cec2c040358b2e1dfa011c007002e08c41248a3f0ade15f40e2801509861ba49c9873880432e3c14a8be4802b005c0038231049200549949327022e044c08a8c9d004205b48f580170462001c12480152652044c08b8115264e008415a879e804306fc1c387c6802b001c00b82310492008400a82210ba900560218021000e008c238803504f23f2c1cf80790242026422b8014806b0124003802308e200f429980430042005c1188249208e365401b918b022a00d40488099087242949598368806b07a40b381c8804700f40218021000e005c1188249017a411c9e9806f248a00d425780490b724b749228fbd224e4b7492285fd0ed61dc4381873b0c6e008c2018eed0b9e49146398c7918ea31dc8b383ac80df3f2c36f809922c2005201ac01727a60124118803d0086001c12480bd048a411c92285b9248a4b747de912725ba17f43b587710e0618dc22580239c1a00d4011821517ad01266168043800e005c1188249019a031c7f192b1000e005c1188249018e03340108fe30ae60e1c11d81bb0dbe0df201ec021000e005c1188249019a031c1229037066615f451f942e806b168c6358b810b0a0a545f6402393ae0a544f64021800e005c1188249017a411c9e9809b008600847fa8035004600f40249331025e12a201ec0170462179c1ee809b004200d400390471fea010c12480bd27a64bc4998858b013d008e0038ff50046005a01ac043002e00840038ff5013608c482393d3006a00f428e804988e22a3201ec01704624ac400b8231000e00847fa8043006a4b1404d8249048a411c9e992dd23ea01ba01ac0170042001c7fa80238462092406680c7208e41542ba83631f7e13ca010c0430136001c00b82310492411c9e98225016214cc0118471007a178435d8021006a124c847901f022a3964002884715a2050c5454021895e10ec8338533044a02f42fe87710eea1cec31b86d70092008403980b5000a02e65678469157102d62f08471010e045407b845f02c64aea039c61300e64b4c10a90ef0b460a742c184930c4901ce2388005022a4922010c60b129e00840388cb11bfa28c42c28a3280e326bc23489aa8093419c4119127189e2da40838071115500f60118037802e08c4958403581d237ca011c0430162419c2998007002e08c48238e0f27a6026c12480bd1f7a00f42f084af0d76008c169804909521dec3ae81e70e121cbc01b807302e200d47768ac6806f00dc52340239f7a419c11285fd0ed61dc439d863700460a9454d8ca518be1f9c75d894f04260082011c7031f7a419c8938023189e2da476b88ab1dda01c65b885ef075900f600380b1002e08c42f383dd016a11f40218fbd20ce411c70793d30136092405e824500e20b4c024803c80e3419c06385fd00e21dac3ba82a5194a1cac35086d7018502c600b80070462092412280b107e2047a037c0bd104601ba058c017000e08c412480cd018e415405c8007002e08c4823809b25ba010c98e85e707ba3ef49e98249017a0914038809f85a61b6463740718bfa18e405d4043800e010c7fa908708e20cd2037c071224d010e00380170462010c12480c7019a3f8c9584043800e005c1189047109a383c9e9809b0492033406380bd1fc6179c1ee804305a6027c02481d5007b12a401e80b08087213400b8231000e092406380cd1fc6)) (q (ReplayFast.packedGroup 6 0xa404a80c0814b009475483a9008e353c0488e9b01ba013605a86f8808f009475483a9013a4f44026813b013a190ca0a9009013500060008ea51d56011c7558ea70116021c0128ea9014a00ae6a78e7b005639c2052c2e3004a3aa41d4809d2391011e02386490dfa0292023c0251d520ea404e80470785029604e80251d520ea41e140478112393402580251d520ea404e86fb0dee1b9402392530401011e0458e9b03f207cc7578e970aa2011c8ce837e808f022c0438d4f004a02ec7544001804a3aa475583a90002011c75382ed014a36d4043808b1a9e3a6c0fc81f301ba3abc74b86fb27ce190c05dc3891d4639ec12c40a59d56009475483a9014a194c37e80dc814b3aac00080a51a9e024405d40a5804a3aa41d480c31d36025405240c3813a037437d86431b2e08243a640a5804a3aa41d4809d1fce013404e80a4808f009475483a9013a037437d86f90c861b74378864d008e3a6c0458095012236d46a780a581865052023c1f903e6011c0538db4808f021c6a78ead1d5e02740128ea9018a3a8c016825905be53241828199014900060128ea91d560ea40238db5010e022406e8d4f1c9a0094754809d0186000206ec09d004a0f0c7544001808a1bec37b86430402000402a4047804a3aa475583a9013a017420e8e07008e04dc79840c1804a3aa41d4809d1cf63e6204ecead0182009475480dd0a0e106404e8eab0122021c0478e9b1b6a3934053864b0e2e061206ec61d083203061a280251d5216ec752834726d63a8a012c09901263a6c6a780250182505c73840b58c9a029a054cead018a3a9202bc61b1d4100960498d4f008a02346da802900ba025c72680991d361974077809b1bb602a420e841b1d4a0374755812d01ea015c31f86430dc252e47ba8ff106623a8474b8ea305b602d40b38041004903d60498d4f012e393432e80ef1bb61074054809b068a454c020840d1f7e03541c78f2680af024c04c8e7b00ad032620d865c8187107432e40c1813202346da86410c9a02ee74d80a78cb639c204ecd4f1d5216ec1a690071d45026e7268d4f0cba03bc7c08dda80f700542c640718bd6159c3b14065800e165c144861f0caa0ada00ec0650136027400e80a700f602ec0614065818201c403281ad01360044a73820f129e00742bb80710182004403281ad29ce083c05391bd0191019604d8065003a029c62f80bb02b9030604d80a700e2072c032816d003a058422980bb8aee46f204dc0a700e2072c032816d013a00743078613013610fc0af821302c63c4438580f481370274032801d00e2029c060809b1e2202ec2de8bf4818300440328229003a01c4053860f0c26084c14f94e7057e06b40d481a50d9e1b44369872b0d421af435b86371e223f1c0bf818102e2456c89e869309be37f401983ab0b9a12d46c0825280cb00747ff80a68023007403881cb014e02fc3e080c1020a05ec0c68d89042605dc0328ccd02e2167c0088b35097a05ca032c0a71e220072008c07102f602fc0c68d890426029c00e81cb0f820304082860f0c26431425880110e56078459a875100ca15c41bd85590b5106360538ff5003905ee05f809d02f505ce05f8b3308d22d120b7c26f038a3ae204dc09d013505ae972925a817f1954003401d800e01c404e816f111e083c96e80a70c2602fc0b887610caa2dfc0b982bf0d9e1af400e818c817f01c404e816f111e083c0e580a70c1e064c0b6831b02d606b46d3869f1f4606345bf80bf053a09bc1188266832701c404e816f111e083c96e81cb014e183c309865516fe05cc05f81a31f3605ac78088b11f62089415b8e7c831b02740b780710396029c0b6831b23ee05aa0c5c52f1d39061e1088171075d060e8a8925a830333842348cb282ff28cc2348a2082c7277423489d882bf029c03881cb02da2e642348bae82bb32fc2348cec820b2ba42348aec81eb116c5ca40b984e6451c001407180e202760a7800680e3001c08292d30caa0dac0af80b900e2184c0538163013a03040ae829f1f5e1b3c35e8fc701ea118c924410582c6057c0538f29020905ee57e846915fd05de4e18469138d0416082865516fd04164d3888f02de085423180a721f60c6c3078613049a05cc7d786d10da61cb431b88930b4622c42c1810f0c3e03341fa82b7020a08cca2087a282e7029c14e829f0e9605aa0b7cf0717b505ae5c284691701058e05392dd1e522a6a0afc46323d6057a0b0c7cb1945057e0538ff501390576534846914d9029e4ae8463014e3f843a240a7962225a44ae8d9f014e05c40ae8c2f0422183c30987f50ae20ce41d891e128de4efc0298e8682bb144c4ae415b84de44e20acc599036d055e806881282a715a470a93891e3105460438df6829f10cc001414988de1e6a09fc569274504e609c8954827b165c097413980763c4461441318aca075a097d2610075035e06b8c0f13e60844541405b8302350200cc43300b6006407341258a4250d2091c14321d5047e08f8006821f001c08782491f3a41d4125811f84e6045208bc2992601045620c835a821f001c2ff824a8217024c04885c48207107c79d41018ac617ac77e875d05f21cfc73f40fd874a3f5a07cc287214d004e33286e10766004c90840bf841e02fa07bc455095903a68bb808701d241d4124808f08e23d1a079c4a502a9) (q (ReplayFast.packedGroup 6 0x45c50e404180622cbc0198b93053e181c14c801d258e01046568e1529ce0afc2e381a3035a1b4465586b70ade515493b93da808314ac0188b2f00662e4c1148299274e4ae49658cab1952160c25c8130804715a46568565195615ac653803300624b1c5978b9329ce068c0114033800e010465681cb008a4e9c0194045943a083c0188b2f039614ac2928ca7195249dc0b8915125fd01060208a1d0c0a326c0188b2f28c6180c65585830b2e18d46544041842615a42cd803105320ae40e5801d143a089402080451e56447c0654045965e17ac653852124ee063c6834041803a0a6450e859b0572072c1128213008201146888152808b05c49278ca68083072c019c16d12d500c6018806f172500c601882990fd21fac00e8607006632b42b48213008232bc2f4910f0fb646041c990810bde482c15083ab277a5092020c033195a084c2b4860705320ae40e5801d04de089468687588067181c0038a1d0532007499f9119194e32a425880788063001c0188041143a4cfc88c8ca7207e32a2018c0410fd200746568031006632ba018c213035a159430182990bd21d543b186151e32443c3ed85870b123e8c35385d12416077414180310d0d010629e81cb01be25aa019ccad042606b413b853d0572072c112816e80572fa426b84f7003a28740198b930c0e0a540158cad00e21acca118b2f02b6001a015c02b000d00ce4b5806f165e001c26b81ff1cf232ac50e8be9005632b4016c585042a3bc2015cbe900560a544b58b930f3a3192015cbe90caa2cbc2f584d7005639e478b81ae805715e400e802b00e62e4a015d1eb003a08cc83a803f053a3c5c65586031e56081c2ea896a8053086c0c74025a6562b342b48cec80434f347e480fc802710c4003400f885a001a005c5e3081a1fca000c001002600a46da8087005600a46da80871a9e01140458e9b001e3aac0098e4d025a0094754849700160ea4000809d00663a5c01681cb1cf60164010863f0c8a192475086810dfa03e40a5868d1c6a08343c34033808a04b424b83a900c207cc6d18f751f821a04321814b042a0162016c0291b6a021c6a7804501163a6c0078eab0026393409680251d52125c1d480010bc617940b281c105160a1471a8ea100be0aec7c2402b8462026a014c00f1d56004c72680251d52125c1d4809d07861be43268069006239c2009c0891b6a023c6a78029012a3a6c04e8e7b1ce2365c0ec90ae801710ec0128ea9001e3aac1d4809d002636d402e802d1c9a023c04a8d4f1d3601140148033014a3a94020841d1c0e012ca0e8e350056011c0338ea10016192a025c029008a017433a86770c8619440428d970412019a023c0951d36023c6a78001013a3e0c01581130eca03ac6ed4041801e02947528eab026e10747034033805a39340098db5001e02d4755402d802636d40128ea9001e3aac1d48001013a04ec24b812d00823a840198e07008e3a8c24387190e3a199c3419213028e376c016865c808f22b49554041801e3aac0128ea9092e004c6da80411c960aec74d8091008e353a020c00f1d5604b40128ea9092e0ea40204013804a3aa40078eab0752000404580891d36393424b812d002600cc75082bb1c96010633d8717090d00ce059826280270094754800f1d560224726849701163a6c0438d4f013a381c32e848b0cfe19ec341864300261bf49e580411d4a37ac75190070a0e3aba016c36122ed00ae00085e30bca072c0e8804a801f0094754800f1d4600b40158d4f279a18fc3708da1006500b6016802b805600ce20c8ea48057003c75180871b6a00cc0128ea91b421b8c326802a805b106c0078ea3004a3aa46a784191d4a00b416e83530cba025473d400f804a3aa400783ab074e02a4757404b85163a5a020cd4f013a505402c8db501164192007c001004a3aa4025841908363a947038041001e353c8d78f3d0099003e0208ea5013a02440478e9b1c9a04a400781f9018501067e980011a9e03240758ddb015a010420680d5029a08cc11882b6809b028c8558e3480973a840258e4d012a3a6c0fb804d1b6a023c6a7802900ba027420d8e07026a39ec32c404b80963f4c6a7404b804a012c754404d804a3aa404380891a9e3934025c41901de3a92015c08700d236d2000c00101823a9402a8db50056009475480911d3602740258eaf009a0f12025c04b004a3aa41d38057011e39340488e9b00ba52e432580a6805701546da80251d5203047528001018a393404a8e9b1ce200ac7dd865a818b353c01280ef1d5101560608ea5004a3aa4043808b00560094754800101823a9404380890192015475183a7013a18fc32386490d621bf406e83c7018a3ab2077c41b093e381a062c0891c9a022c74d8087004a3aa41d3804b013a0d7c09c80c51d42186c75780ef1d4e34dc00b852b141103be0fc804b2072050473d90a081bb000406080870112032402a8ea31c9a022c74d80251d523a941d3804b013a16747578ead06be015c062c29d057652e416887be80ab021c6a78ea5013a00b402a863f004a3aa43708da08187186c75740018002029475280c19d5a02ee1ab84150d71029675580251d52125c72680891b6a025474d80a5004a3aa424b8e4d011236d40478d4f012a1d343278643005502960ec8e7080033aac0008db5014a393405ac08f1a9e) (ReplayFast.packedGroup 6 0x160c216886f10c600742b083c10bda43f40088046809f0f042d48211002d00f601e886508ca013c434807710c100f627b853d000e11c441e8493053a034c8f5843310661e6c30087b90a56005c42e803d10d101de79488330fda3fd4437404f9e222182023c833000e0a64139885c805b510c00b402190f221440be804f117a22e445a8e8100fa20fc010802d117500860be84f7031e000425c857900ee160c023889107f21cdc39e82070b6216cc3a08697033e3acc010854280ef01dc8f5407d841e05c40c140778c2e17fc2724053852a01da01ec16b22fd00ce0038033111a00f409c8799007500f60038003007a20dc04e8033111a014c78b885e80a721cc00b82150066223414a8f0100ca222a01ec873002e0854019888d053200f442f805310963c0409e888a80a7166c0e5822510e6005c10a8033111a09bc11880531d9214d426285e704de3cb2029c033027a223201ec03d00de212a01ec59b039608944398033111a00f42319043007500f601e8583025e09342b48017042a01f4445817d0c3e063c14e8d07022d00f61268299002e0854019888d00fa00ec7c6856f1116207c30c817d08c6341c06540338066212c0298017007a04e404d8837000e04fc3a886bd000621cc8fb885f0862023444440338066014e029803a8067005c01e8139013620dc10880070076020c44585210d1e08940194083813620dc00b803d027204fc3ad86d70ea21d0400383510106217c0d180b102f221ca04dc0030135014e01e8139000e160c2c28052813700ec04d803d0272005c43982150ac2001c290888b0b0a168c3a9872d1126027632a884a813700f409c801710e608542b0800716de222c2c286010b461d4c396889304de212a01ec03d0b06001c965803a807b00f401d408d8a7a12540b68804807b001c295803d106e40dc402403d800e026c01e808d000621ca04dc5ed085a221a01ec013003a221401e8804811b0a642b281cb2572222c25c85750a7a09c440281ad15be217a029d2611115005e04488270ff6026c03c8821013a005c41780531ffe02e441588291e520232029c7fb002e20bc32a8819013a026c03c801310420224413856700a617ac40e80a31056180c25981010c2a205c0b686c323ee206a051c7fb1ffe208204ec0130ff6208400e80d119ea092204dc7fb1fea2082013cd9b2812009a046c7ed102d014e046881705320a5c029408d811a1fea029c81b00a62072046cf29104102263fd8f11104101360aa947d009901e64738017149210b4416809b0272004c51a8a230bda007404489f900f2273c0a1808d0c0e0a5414f87890d9a157c79388fe8137005c2198a48811b27943ce8a168113005c0a78a48810b062c0014079802e19545244073a2ee14d41f2819703da025c186405f8a62017a008c4c302490036008800c80e314849bb40698076018646b8f1113f9017e848803a80bb1fbc6a44059803a02ac0154057868a014448f8d5080ab38446b080eb1bbd01064d68eed135500de35280408047001c219892700ae008c5ba8003002e00544ee8b631766163432a8bb115da017c10a8bad02fa016427991bd05f200dc383869500a90166011857b1709015e216805880472eac4ee8003000e015c011805f00c1015e0018b6313ba2dd4137805727fa219c0aa8e5b00a2017469e405784de2dd44ee8bab00560bfc433805100ae359402ed177272d015e13782310f1a3fba011cb85002e2ecc03489dd002e2ecc0118a6d02e2015c292842d00b9008e4ee8023175e367c5cf8f2928ce2cb401583df25dd008e5768017176601c45d685f302fa008c39b84e90b06364400181ae8047005c5d9807109ae3df4011406784e614c4001405f80be019a038d4830b21019e083807100ce2eaa038cb630a424ae45d8821510ce50e4112807116ea03940288d6080e3450c5c24067800e10b45b18bb1042a159c00e93bf00ce2ec4015925105fe01a62198b7480cf159c2f585d309663cac38d8bae80c32ec45768bad030e29b402fcb851e52249a02ec02b05fe219c02e89dd00a2352c7e98e8e80bb00ac00e80b913ba05c4536810f00ca02f42c78bae80b3005c5d9405580aa067a011cbab16ea015c0b88a6d175a1cac5c2805917623ed417f8b2d004501665c287031b3e4c2c01582ff006d015e5768bad0962015c395927d09c22e1417f930b0045015e0be8691033a01560288866809b39b473583491a81012e21b8275063100f6295803c808f1ab484991da807b2a3c18e803c808b0234090404182fa0002015c0070caa008e597802b24ee008c0038273007f1a94000402b800e02e4011c023156200fc6568579000e086c6548041194e008c0158ab0808300fc656800700462ac4295903712d500fe5978be9000e008c5588041194e15f4a059277031e000401f8295172625ac2ff85d8807f001c0118ab10afa287410a803f281632a415f8f010da22e4c3968f17112632aa01fc02315620a7414f8b931ce608cc01f8248808300745f48b2f143a08542b385eb289e2e4c119804109ae09240188023156231941f2809923a625aa020c023156225ac7e58c64806709bc76440318866001a011c0070046053c5f44023808e00c4597803317260a7c00e86070082329c2f580230089011e0118031165e00cc5c9829f0c0e007465785e9008b)))) (q (q (ReplayFast.packedGroup 6 0x4c016804b0572089400385ff003e01bc0aa803c806b001c2ff806f003e063c01682b9002606f411281cf006a0554021804b007b00f46748049271d012e10a820f159d00f601682b902aa004c11280070bfe39640ab805f02e200f2021c155044a2d0c66f8f5301ae3d9a01ac1bf046641d406380cd015e108200fc06f0466001c00f93af004d007e03782b9009600d400f8155021e001c3ce93af00b1007e01a804b00de004c003801f0f3a043c02c85ff0a5213e4360804280b3001c2168233021a178400984331ede00ec8bb88028087001c037842d046604341d08f8100b217fc294948b008600ea02cc5e1011a001a00fc0350bc2001c037842d021e007c79c81890bfe105428c40358096001c216802b005a0e8411982b90bce016421980070bfe01bc8d182330bce10b4178851b021e001c2ff83e522ee00d404c8df680b3001c037842d0466004c3008047252614a41fa803b005201cc17f8f52809700b415c8013000e1484a1c822502da0094330829d009e012c02bc3fb003a17b408b88f8809f0ae40aa860319da1c8410a8d04805b001c0168a3100ae003c00e802b0bda0164300804f098650e47c689af14664b7c384844b021d013e003801300f2003c00e802b145e013c3038295015610cc0344059801e00ac00b8057005a28c415c801300f2001c2ff85210a52011c517806905fe00a40118607052a0162014c0070a5214842ff801304664a4c360802900e60f946b2813b01c1015e0168a310572004c03c800704de08c403780230c02036c30382950a5228bc03485eb0ace016435186cb02aa51f430f829d0f120b0446c80750da6367c31b8225135e1d3c782402d800e00b432a89c6805b00b4027c02311be1e74507404b885a00aa016c29f0c0e093427b82b9002601e446f802d0096007401585ed1c2a015c4d7404b809608f429a402d853e0a5415c801300f2001c02782bf005a015e7948a0e809f0a5430386cf086610b4034801d005601642f68a2f0dde3c449278c34807b496c3998697033605f457f8299277d00b69be89ae805305d428381030c39004e003803d0bfe004c2ca8007007a09bc014842d050206242d5851a8027001c01e826f031e10b401693a700520a0402b8031002608cc83a930f01fe1cc2009c007007a10b4009806104860f94045804e80c3001c033803d04de1774043842d0862004c01480610c3201b41c8912480db021c045807a80c3001c033803d04de17742168431002600a42bb809d00f5015e003803d04de063c2168067005210c40aa802d274e015c30c8ff700621e6c03681c5013a018446c407b864a05546fb801728fa0edc03e404f802600ec003803d086200a4033824322ee013c6fb804c80db08cc314907480c30204002805f814a1ff202bc029000e10b4140802d274e070c2198029000e00f41378057046641d4036804f1f024f7a02bc0130076001c01e826f0c2e10b40338029086205549d385dd06b61064249847f00ae02640488d7508e6017a02bc3d30b8900b6110802c808b051400b402d8af219ac2e24013800e14ac2ba8013065e0884009c007007a14ac2ba84f51fa609bc95c818f0b1a13242f184af00ce00a400981550f32070c0228207259602642c1808b00f617741ad805700c23ff43908145005a1ff42b281ad0a8a1d1c3538da71d3206546ac406182aa051404440578aea14ac27a8419090216342f184c900f63f4c25780670026055495c879904de0c4405380cf00ae018404dd47d00b5015e00e80bd089a13d417c81551ffa1c84054809b00ae028c16140a9803a00b440484050e0e1cfc3fe85652215029e2ba852b09ea10cc05040a58a2e23ba051c82501da35343c98d42813726140be89070daa503203dd07505260c443e14045800e14ac2ba84f5005217141ae804520ea0f4c0504045800e00f413785750a5613d42e2835d2572063c7e98df70112019c014801302aa17741e980a1028900a6003807b0052004c25d80070ada10b40b68045086603a2022c09b0c2e3fd4003803d04de019c0518249021a031c21980830076013c6ba809700890276003803d04de019c04e40a3800e00f41378243046e185c0338083267902762d684ac81070e740884029800e00f42ff8083000e00f41378029013a028ca4085c48147092483a91bd214e0254045811c8107001c30c847b007a09bc0148a3f09763fd403382431b2a026c9d3810b02da02746fb809906b61064041409d800e46f49d384bb147e05b47de8ff5258a186423d846300ce005c07889eb1292048c507409b807a17fc003408d9ede020e21987948043008445b402f9cd621ec6f08e3d1d7e37040178eca80fb37d469f80eb1ba901de14f841080bf00740a28e8d101a20242448810809f404c2d58342808f17747c09292807b00f400386010b5e18749688067008e3ce425640478462104c20d8268807b001c298805f007a011c20c804e808f00f400386010a62017c023823100ed011e0038601007a14c402f8047046601de05d804f8d820c32023c00700ce0d6a01ec0070a621804295824b081a0c941f28ff5001500b60168013004500b6400802d10da3ffc430402d805a00f4435402d800e10cc019804710d2158c4308f29106600b43958751009e21bc2928656808f001c21980330c06125493092b901b6) (ReplayFast.packedGroup 6 0x1c140ab401182aa026c034400d800e02fc000800b1e5e063c7e9842d003a17fc13980030026178c12182370466039c9ef91f302221204006803b064a003c04c8095044a016c794815702d23d4a007cdf700aa005a006c007000217fc13980bf002650d427782250c2e37dc99e801701e6147a005c00b05e23dbc121810e8017001c21685ff1f3a05d4005935f06563c32005c5a5021d000605f8013000e180400580b9001a004400c8001044a39ea000c007001602e405f86010a52003c000839d0a4201947948b7d064a0e041a08c428003006405f8007001602e400880010c0200340aa865f001e0094003860100161484294803b0172000c00981571ea60fdc40440259e7202fc00386010016003405c804700321484294803b00a234b4008800109ee000c0128d6b077604cc15b8d62804b002c0038019017e02e40088601001a026473d4019800e180400585210a5200ec05f80b9008e000c0098079002e0f04007801d01e2009c00c89df13e60a5403b89c88033004c03c80190049009e00b80070c021484294803b0172004c1199293005201cc0a180b6804b0f044ec89d322d21c7c82b4019802601e42b386070f0a0a5c14a89a511aa3ca44f54011804a001a006c0070a5245dc087400b800e004c89c8007017e063c300800300260064297804700163c4411e86c109f200741ce801109d64d94797878d064e3d0c79c824504961864173808323e602f408c811b090200340e58951059e4cd410382b7034641b40938583004e01a4019803f005647a46b5402b9f1e2f141288b0a804f1b043558f39004e00ac06c81911f1e141470d8685055201ac071402b807e01740ca8d6a804f01e447f85a6801b00741128e7b00f201a447f800d0935004600c80bf0016001c300852f00263c4427c86c1031e46dc1128011061a39ec03440118a1e008a005c0bf0032011c00386010a5e063c00982450d82004400540238026106406940119cf608948db824b02560282005c5e30d82055400b8d27001613cc2bd88d8801b1c7c39187030c6e027c78280408007001c32a8007029e001c008818f00060034600887913e22bfc601817d000217fc216802b006a014417f93908023000c00680070046009c2ff842d003a00ac00380b91b363014600810f017a0042013c00d00060e840118007017227c457f8601008e0004294803b00a2043c79c91771cf634b404a82b71f6d008e00380b9004600963008f3901ed008e00380b9180217fc216801d0056043c05e8243004e3014008c58f0069000e00380bf002214842168003031201c4219832a800700440038521001a00644f88003004603946fb402380220064006914317b5004600c80bf000600340098007031e004200cc085000d004660389f115fe300c0be80010bfe010c74f937d1501000e009800700221954001401181721484a1d4003801a004c003818f000609cc2ff8c03044a27c460391b3249e3f4c602858502b1000e00680070c0214bc00189f115fe00dc601400d8026001c15c80190046003401282250caa39cc15b801108c6187c04c859901161314287924f2476445417c87790f1a10240d1824b0056280c05e807f080a1c047d18f03164100960038655001a006401682b9004a063c0188df71fa6362c009855c8063001c012818f05720064006802d002600c47e9850f0ab900c62ff8e7a804b001c00c800d004610b400e802b0062001c0098f8d0a4250e401284c3052a181c8d184f107ba4e0a018c00701b6148408f91b0801b003400c8039006200f4043808f00923dec11b82488093001c00685ff04de00e40c7802d057200c401e808f00320244040842d005617b400e80230c0e004c0248f5302ae159c0298910807b001c137818f0bfe0064011802d0572004c6fb8207012a089415b861f0492166411b857301163dec0f781a30ef900c6003800d04de00e40c7842d0bfe006401682b9048600c401d917707ca007c6fb4039800e0034137810f007210cc8bb4039801a001c00c802d0572008401ac43300750086003826f021e090c21685ff068a0f9400f8df7056e00e200fc0070bfe09bc04c88c106b5003600c8023005a0ae400980070c02007c1d085290076003c80485dd01ee043c05e91771cf6025411282b700ca1a1414f800c803f001c009913880333ce4037801f031e00b415c8013000e17fc01a803d0096006404a8091004240dc0ac87051ff90086119801f000e00d400982b90032034c20c806f0836024404c80950bfe00b4010814500c60bac21985a4803300b40258215007a072c00f8013000e00d43cf85ff00de09dc15c804f1fa6021c00c8ecb1b76384480e864b0ce203ec0f4909f1c75013e00385ff00de1fc2025c013005a01bc00f818f000e17fc6748b4902fa012c15c8df7011e393c0ab879d1905012e00f801319d200b40378b4902fa22ec01a80070bfe063c04a809101a6106c7048e4f01da3542021c15112a100f6003842d0056007c00980350f3e0a7401682b9044a05b4012804f00ad00d600385ff249e001c2ff806f003e063c01682b9002600d45a18ce319be05f410a8e9f1e2e089201ac0351e2e17ac3e2829d000e17fc037801f031e00b415c8013044a073c025803d0f3a3e6c0218d131d3e05f45a48a57069e3852021cce915960f545038cc6807b)) (q (ReplayFast.packedGroup 4 0x2c1f28fef031e4e4c6fb8155008900560078007000209cc05f800d0bba22a49ef85ff00260054074824900c6031c1ed8097022208b47934015801e00ec00688a90006081c00d8007000217fc13980bf009a37dc010818e801f02fc00088a90006081c00385ff04e6004c072800f00e250b400a84f0801f000400385ff01ca09cc05f88a90006081c216800b05d6063c6fb824906560394818939d002215ec8e0400d8006081c05f8001000e10b42ff823320ea3e0445493df001a493c2ec86290f4a39cc8d98951072a4e72006d07522ee02fc00082331152000c1038007085a17fc139801300760f946ba800f07b5000e05f8001000e10b42ff827300260034001823320ea22a48bb801900c600ec1ed8099001f1e74140804d031237da001c0bf0002001c1398115001a02fc00080070bfe006401d800304863e7492b800f012602447688ecb068e3b32007c007000209cc05f85dd0bfe007c0074019801a001c00085ff04e602fc00980e5236601c4a1684f1044a00560c783db1bee00540084003803600ec00680bf0002001c216801d0bfe09cc001801300c6007c1ad84810826468c25694810b061b9c03c400d800e02fc000800b1e5e063c7e9842d0bfe09cc009800d05d609249ce83e50af63c44927861902aa0e3400881591ffa) (q (ReplayFast.packedGroup 3 0x81c05f8001000e17fc1398013001a177400585e3048608dc087818f000a039492784ef09da37dc011861700224f7c1aa4005800e02fc000800b0486043c0c78237046a1794139800d0bba000c103842d0bfe004c01d800f002a05540848017010e00240e080d7005e001417f88f4802f37dc0224015801e02fc000800b0486043c009803b000e063c11b800d0006081c21685ff04e603a4041933d1bee11f41db88ff05e9003e05f80010016090c0878007031e08dc139800d0bba000c103842d0bfe3f4c1928df70292005c088814501e621d499e400b800e000413980bf001a17740018207085a17fc00780151fa6) (ReplayFast.packedGroup 0 0xe10c400384330006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33062 : (runProg 6 (evenMask 217) (s33062,get4 s33062 0) p33062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4737 u14 14) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1146 7),(R Z5130 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u44 44),Z5632,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z7205 u28 28) u82 82),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4835 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1470,Z5240,Z1470,Z1470⟩,⟨Z2401,(R Z5734 u38 38),Z2401,Z2401⟩,⟨Z3472,(R (R Z7520 u52 52) u82 82),Z3472,Z3472⟩⟩,⟨⟨Z631,(R Z4934 u14 14),Z631,Z631⟩,⟨Z1732,Z5437,Z1732,Z1732⟩,⟨Z2640,(R Z5989 u28 28),Z2640,Z2640⟩,Z3707⟩,⟨⟨Z938,(R Z5034 u14 14),Z938,Z938⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5532 u38 38),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2821,(R Z6883 u52 52),Z2821,Z2821⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1224 72),(R Z5153 u84 84),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R u107 Z2228 107),(R Z5656 u38 38),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7270 u52 52),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4860 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R Z5260 u38 38),Z1555,Z1555⟩,⟨(R (R Z2480 u44 44) u64 64),Z5764,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4968 u14 14) u38 38),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z5457 u38 38),Z1757,Z1757⟩,⟨Z2694,(R Z6721 u28 28),Z2694,Z2694⟩,Z3760⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5058 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1975,Z5560,Z1975,Z1975⟩,⟨(R (R Z2899 u52 52) u64 64),Z6900,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4778 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1280 121),(R Z5183 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,Z5683,Z2304,Z2304⟩,⟨Z3352,(R Z7398 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z455,(R Z4890 u76 76),Z455,Z455⟩,⟨(R (R Z1629 u28 28) u64 64),Z5287,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2525 57),Z5784,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,(R Z7680 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z768,(R Z4987 u14 14),Z768,Z768⟩,⟨(R u107 Z1805 107),Z5486,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z6791 u52 52),Z2735,Z2735⟩,Z3803⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5091 u38 38) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2047,Z5582,Z2047,Z2047⟩,⟨(R Z2928 u128 128),(R Z7014 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4429⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4815 u38 38) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,Z5220,Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z5705,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4915 u14 14) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1668 1),Z5310,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2584 u52 52),Z5839,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5007 u14 14) u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1859 108),Z5513,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2774 62),(R Z6837 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3837⟩,⟨⟨Z1102,(R Z5110 u84 84),Z1102,Z1102⟩,⟨(R u57 Z2093 57),(R Z5604 u38 38),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),(R Z7150 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4545 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4741 u14 14) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1183,(R Z5136 u84 84),Z1183,Z1183⟩,⟨(R u108 Z2173 108),Z5636,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3181 62),(R Z7225 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4842 u76 76),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1487,Z5244,Z1487,Z1487⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5739 u38 38),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3501,(R (R Z7526 u28 28) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4954 u14 14),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1740,Z5441,Z1740,Z1740⟩,⟨Z2646,Z6419,Z2646,Z2646⟩,Z3713⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5039 u14 14),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1957,(R Z5537 u38 38),Z1957,Z1957⟩,⟨Z2829,(R Z6887 u82 82),Z2829,Z2829⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4763 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z5166 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5660 u38 38),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3318,(R Z7290 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4864 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1564,(R Z5264 u38 38),Z1564,Z1564⟩,⟨(R u108 Z2493 108),Z5769,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z4973 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,(R Z5461 u38 38),Z1761,Z1761⟩,⟨Z2700,(R Z6746 u52 52),Z2700,Z2700⟩,Z3775⟩,⟨⟨Z1028,(R (R Z5062 u38 38) u84 84),Z1028,Z1028⟩,⟨(R u7 Z1986 7),Z5564,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6906,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4211 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5190 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2318,Z5688,Z2318,Z2318⟩,⟨Z3359,(R (R Z7409 u52 52) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4898 u76 76),Z473,Z473⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z5819,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R (R Z7695 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R (R Z782 u8 8) u14 14),(R Z4992 u14 14),(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨Z2748,(R (R Z6796 u28 28) u82 82),Z2748,Z2748⟩,Z3823⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5096 u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2067,Z5590,Z2067,Z2067⟩,⟨(R u57 Z2935 57),Z7042,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4471 u38 38)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4820 u76 76),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1391 u123 123),Z5225,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u62 Z2360 62),(R Z5712 u38 38),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z7465,Z3427,Z3427⟩⟩,⟨⟨Z547,(R (R Z4919 u14 14) u84 84),Z547,Z547⟩,⟨(R u65 Z1694 65),Z5421,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2592,Z5844,Z2592,Z2592⟩,⟨Z3649,(R Z7789 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z859 u82 82),(R Z5013 u14 14),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1867,Z5517,Z1867,Z1867⟩,⟨(R u62 Z2787 62),(R Z6842 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3858⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5115 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5610,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7173,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4747 u14 14) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1195,(R (R Z5142 u38 38) u84 84),Z1195,Z1195⟩,⟨(R Z2187 u122 122),Z5641,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),(R Z7246 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4849 u38 38) u76 76),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5250,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5744 u38 38),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3509,(R (R Z7559 u52 52) u82 82),Z3509,Z3509⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4959 u14 14),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1746,Z5447,Z1746,Z1746⟩,⟨Z2655,(R Z6525 u52 52),Z2655,Z2655⟩,Z3737⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5044 u14 14),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1965,Z5543,Z1965,Z1965⟩,⟨Z2852,(R Z6891 u28 28),Z2852,Z2852⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4769 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5173 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5666,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3326,(R Z7305 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4880 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1583 127),Z5270,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2509 57),Z5774,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7610 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z4977 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),Z5467,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2709,(R Z6762 u52 52),Z2709,Z2709⟩,Z3782⟩,⟨⟨Z1041,(R Z5067 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1993 7),Z5569,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2911,(R Z6944 u52 52),Z2911,Z2911⟩,Z4237⟩⟩,⟨⟨⟨Z161,(R Z4806 u76 76),Z161,Z161⟩,⟨(R Z1363 u28 28),(R Z5211 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z5693,Z2332,Z2332⟩,⟨Z3376,Z7427,Z3376,Z3376⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4906 u14 14) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1653 u94 94),Z5296,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2550 121),Z5825,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z7725 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z800,(R Z4997 u14 14),Z800,Z800⟩,⟨Z1845,Z5497,Z1845,Z1845⟩,⟨Z2761,(R Z6816 u52 52),Z2761,Z2761⟩,Z3827⟩,⟨⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R u72 Z2071 72),Z5594,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u57 Z2941 57),Z7071,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4503⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4824 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1427,Z5230,Z1427,Z1427⟩,⟨(R u126 Z2384 126),(R Z5725 u38 38),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R (R Z7491 u28 28) u82 82),Z3441,Z3441⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4925 u14 14),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5426,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u82 82) u122 122),Z5850,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3663,Z7822,Z3663,Z3663⟩⟩,⟨⟨Z877,(R Z5017 u14 14),Z877,Z877⟩,⟨(R Z1893 u38 38),Z5522,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2806 126),(R Z6854 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3862⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z5120 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5614,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4753 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1205 u8 8),(R (R Z5146 u38 38) u84 84),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5648,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7250 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4854 u38 38) u76 76),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u62 Z1515 62),Z5254,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2469,(R Z5750 u38 38),Z2469,Z2469⟩,⟨Z3517,(R Z7576 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z691,(R Z4963 u14 14),Z691,Z691⟩,⟨Z1753,Z5451,Z1753,Z1753⟩,⟨(R Z2663 u123 123),(R Z6717 u82 82),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3753⟩,⟨⟨Z982,(R Z5049 u14 14),Z982,Z982⟩,⟨Z1971,Z5547,Z1971,Z1971⟩,⟨(R (R Z2874 u87 87) u103 103),Z6895,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4773 u38 38) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1274 121),(R Z5178 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5670,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3337,(R Z7330 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4885 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,Z5274,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z5779,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7633 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4983 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z5471,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2717 u84 84),Z6780,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3787⟩,⟨⟨Z1054,(R Z5071 u84 84),Z1054,Z1054⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨Z2920,Z6985,Z2920,Z2920⟩,Z4331⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4810 u76 76),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R Z2342 u125 125),Z5699,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,(R Z7442 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z496,(R (R (R Z4910 u14 14) u38 38) u84 84),Z496,Z496⟩,⟨(R (R Z1658 u94 94) u128 128),Z5303,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2566,Z5832,Z2566,Z2566⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5002 u14 14) u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1853 108),Z5506,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2769 u125 125),(R Z6827 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3831⟩,⟨⟨Z1088,(R Z5105 u84 84),Z1088,Z1088⟩,⟨(R u72 Z2076 72),(R Z5600 u38 38),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u57 Z2945 57),(R (R Z7093 u52 52) u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4531 u38 38)⟩⟩,⟨⟨⟨Z293,(R Z4831 u76 76),Z293,Z293⟩,⟨Z1449,Z5235,Z1449,Z1449⟩,⟨(R u126 Z2391 126),(R Z5729 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R (R Z7510 u52 52) u82 82),Z3449,Z3449⟩⟩,⟨⟨Z618,(R Z4930 u14 14),Z618,Z618⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨Z2632,Z5860,Z2632,Z2632⟩,⟨Z3690,(R Z7846 u52 52),Z3690,Z3690⟩⟩,⟨⟨Z917,(R Z5030 u14 14),Z917,Z917⟩,⟨Z1903,Z5527,Z1903,Z1903⟩,⟨(R u126 Z2813 126),(R Z6872 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩,⟨⟨(R u7 Z1139 7),(R Z5124 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5627,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7200 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4738 u14 14) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),(R Z5131 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u44 44),Z5633,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7213 u52 52) u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4836 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1472,Z5241,Z1472,Z1472⟩,⟨Z2403,(R Z5735 u38 38),Z2403,Z2403⟩,⟨Z3475,(R (R Z7522 u28 28) u82 82),Z3475,Z3475⟩⟩,⟨⟨Z632,(R Z4935 u14 14),Z632,Z632⟩,⟨(R Z1734 u38 38),Z5438,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2642,Z6009,Z2642,Z2642⟩,Z3708⟩,⟨⟨Z940,(R Z5036 u14 14),Z940,Z940⟩,⟨(R Z1922 u69 69),(R Z5534 u38 38),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,Z6884,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4758 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z1228 72),(R Z5154 u84 84),(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u107 Z2230 107),(R Z5657 u38 38),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7276 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4861 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R Z5261 u38 38),Z1556,Z1556⟩,⟨(R u108 Z2481 108),Z5765,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z703 u94 94),(R Z4969 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5458 u38 38),Z1758,Z1758⟩,⟨Z2695,(R Z6729 u52 52),Z2695,Z2695⟩,Z3761⟩,⟨⟨Z1023,(R Z5059 u84 84),Z1023,Z1023⟩,⟨Z1976,Z5561,Z1976,Z1976⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6903 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4201⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4780 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u90 Z1317 90),(R Z5185 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2306,Z5684,Z2306,Z2306⟩,⟨Z3353,(R Z7400 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4891 u76 76),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1630 u64 64),Z5288,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2535 121),Z5786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7688 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z777,(R Z4988 u14 14),Z777,Z777⟩,⟨(R (R Z1814 u67 67) u103 103),Z5488,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2740,(R Z6793 u82 82),Z2740,Z2740⟩,Z3805⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5092 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2052 u8 8) u38 38),Z5584,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R Z2929 u128 128),(R Z7029 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4816 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,Z5222,Z1379,Z1379⟩,⟨Z2348,(R Z5709 u38 38),Z2348,Z2348⟩,⟨Z3415,(R (R Z7451 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4916 u14 14) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z5418,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z5840,Z2585,Z2585⟩,⟨Z3644,(R (R Z7761 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5008 u14 14) u38 38),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z5514,Z1860,Z1860⟩,⟨(R u62 Z2777 62),(R Z6839 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3839⟩,⟨⟨Z1105,(R Z5111 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z5605 u38 38),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z7152,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4547 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4744 u14 14) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1189,(R (R Z5138 u38 38) u84 84),Z1189,Z1189⟩,⟨(R u108 Z2175 108),Z5638,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3182 62),Z7227,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4844 u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5740 u38 38),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3503,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3503,Z3503⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4955 u14 14) u38 38),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1741,(R Z5443 u38 38),Z1741,Z1741⟩,⟨Z2649,(R Z6443 u52 52),Z2649,Z2649⟩,Z3715⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5040 u14 14),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1960,(R Z5538 u38 38),Z1960,Z1960⟩,⟨Z2831,Z6888,Z2831,Z2831⟩,(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4764 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1250 57),(R Z5169 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5661 u38 38),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4865 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u63 63),(R Z5265 u38 38),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2498 108),Z5770,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R Z4974 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,(R Z5462 u38 38),Z1762,Z1762⟩,⟨Z2703,Z6753,Z2703,Z2703⟩,Z3776⟩,⟨⟨Z1030,(R Z5063 u84 84),Z1030,Z1030⟩,⟨(R u7 Z1987 7),Z5566,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2905,(R Z6907 u28 28),Z2905,Z2905⟩,Z4213⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4801 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5208,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2320,Z5689,Z2320,Z2320⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z476 90),(R Z4899 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1638,Z5293,Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z5820,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z7710 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u8 8),(R Z4994 u14 14),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1825,Z5494,Z1825,Z1825⟩,⟨Z2749,(R (R Z6804 u52 52) u82 82),Z2749,Z2749⟩,Z3824⟩,⟨⟨Z1076,(R Z5097 u84 84),Z1076,Z1076⟩,⟨Z2068,Z5591,Z2068,Z2068⟩,⟨(R u57 Z2938 57),(R Z7043 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4489⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4821 u76 76),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1393 u123 123),Z5227,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2377 126),(R Z5713 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7466 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4922 u14 14),Z548,Z548⟩,⟨(R u65 Z1695 65),Z5423,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z5845,Z2598,Z2598⟩,⟨Z3651,(R Z7801 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z868,(R Z5014 u14 14),Z868,Z868⟩,⟨Z1871,Z5518,Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z6843 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5116 u38 38) u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2115 121),Z5611,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7179,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4748 u14 14) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,(R (R Z5143 u38 38) u84 84),Z1197,Z1197⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5644,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3193 62),Z7247,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4851 u38 38) u76 76),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5251,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5745 u38 38),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3510,(R (R Z7564 u52 52) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z679,(R Z4960 u14 14),Z679,Z679⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨Z2658,(R Z6527 u52 52),Z2658,Z2658⟩,Z3738⟩,⟨⟨Z971,(R Z5045 u14 14),Z971,Z971⟩,⟨Z1966,Z5544,Z1966,Z1966⟩,⟨(R u127 Z2853 127),Z6892,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4770 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5174 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5667,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3327,(R Z7312 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R Z4881 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1586 127),Z5271,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2512 57),Z5775,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7625 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4979 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5468,Z1788,Z1788⟩,⟨(R Z2714 u84 84),Z6771,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3783⟩,⟨⟨Z1044,(R Z5068 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5570,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R (R Z6957 u52 52) u82 82),Z2914,Z2914⟩,Z4239⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4807 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1364 u28 28),Z5212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z5694,Z2334,Z2334⟩,⟨Z3380,(R Z7432 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4907 u14 14) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5299,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z5826,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3617,(R Z7730 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u72 Z804 72),(R Z4998 u14 14),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1847,Z5500,Z1847,Z1847⟩,⟨Z2764,Z6818,Z2764,Z2764⟩,Z3828⟩,⟨⟨Z1081,(R Z5102 u84 84),Z1081,Z1081⟩,⟨(R u72 Z2072 72),Z5595,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u57 Z2942 57),(R Z7072 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4513 u38 38)⟩⟩,⟨⟨⟨Z290,(R Z4826 u76 76),Z290,Z290⟩,⟨(R u90 Z1433 90),Z5231,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),(R Z5726 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7494 u82 82),Z3443,Z3443⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4926 u14 14) u38 38),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5427,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u82 82) u122 122),Z5855,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3665,(R Z7825 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z880,(R Z5018 u14 14),Z880,Z880⟩,⟨(R Z1894 u38 38),Z5524,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2807 126),(R Z6861 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩,⟨⟨(R u7 Z1132 7),(R Z5121 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5615,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),Z7193,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4754 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1207 u8 8),(R Z5149 u84 84),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5650,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u127 Z3257 127),(R Z7251 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4855 u38 38) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1521 u14 14) u26 26),Z5255,(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5761,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z696,(R Z4964 u14 14),Z696,Z696⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨(R Z2664 u123 123),Z6718,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3756⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5051 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1972,Z5548,Z1972,Z1972⟩,⟨Z2878,Z6896,Z2878,Z2878⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4774 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R Z5179 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z5680,Z2295,Z2295⟩,⟨Z3339,(R Z7351 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z436,(R Z4886 u76 76),Z436,Z436⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨(R u57 Z2521 57),Z5780,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z7641 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4984 u14 14),Z758,Z758⟩,⟨(R u107 Z1793 107),Z5481,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2718 u84 84),Z6782,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3789⟩,⟨⟨Z1056,(R Z5088 u84 84),Z1056,Z1056⟩,⟨Z2035,Z5577,Z2035,Z2035⟩,⟨Z2923,(R Z6990 u52 52),Z2923,Z2923⟩,Z4403⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4811 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,Z5217,Z1372,Z1372⟩,⟨(R Z2344 u125 125),Z5700,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z499,(R (R Z4911 u14 14) u84 84),Z499,Z499⟩,⟨Z1659,Z5304,Z1659,Z1659⟩,⟨Z2570,Z5833,Z2570,Z2570⟩,⟨Z3632,(R Z7743 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5004 u14 14) u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,Z5509,Z1854,Z1854⟩,⟨(R Z2770 u125 125),Z6828,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3832⟩,⟨⟨Z1098,(R Z5107 u84 84),Z1098,Z1098⟩,⟨(R Z2077 u103 103),(R Z5601 u38 38),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4832 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1450,(R Z5236 u38 38),Z1450,Z1450⟩,⟨(R u126 Z2393 126),(R Z5730 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R (R Z7512 u28 28) u82 82),Z3469,Z3469⟩⟩,⟨⟨(R Z620 u14 14),(R Z4931 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1715,(R Z5432 u38 38),Z1715,Z1715⟩,⟨(R Z2634 u52 52),Z5863,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7848 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z922,(R Z5031 u14 14),Z922,Z922⟩,⟨Z1905,Z5528,Z1905,Z1905⟩,⟨(R u126 Z2815 126),(R Z6876 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩,⟨⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5628,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7202 u82 82),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R (R Z4733 u14 14) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4739 u14 14) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),(R Z5134 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u44 44),Z5634,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7215,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4838 u38 38) u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1484,Z5242,Z1484,Z1484⟩,⟨Z2405,(R Z5736 u38 38),Z2405,Z2405⟩,⟨Z3489,(R (R Z7524 u28 28) u82 82),Z3489,Z3489⟩⟩,⟨⟨Z635,(R Z4952 u14 14),Z635,Z635⟩,⟨(R Z1735 u38 38),Z5439,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2643,Z6307,Z2643,Z2643⟩,Z3710⟩,⟨⟨Z943,(R Z5037 u14 14),Z943,Z943⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5535 u38 38),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2826,Z6885,Z2826,Z2826⟩,Z3878⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4761 u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5155 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u107 Z2233 107),(R Z5658 u38 38),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7281 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4862 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1558,(R Z5262 u38 38),Z1558,Z1558⟩,⟨(R u108 Z2487 108),Z5766,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z704 u94 94),(R Z4971 u14 14),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,(R Z5459 u38 38),Z1759,Z1759⟩,⟨Z2697,Z6737,Z2697,Z2697⟩,Z3762⟩,⟨⟨Z1025,(R Z5060 u84 84),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5562,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2902 u64 64),Z6904,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4781 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5187 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2310,Z5685,Z2310,Z2310⟩,⟨Z3355,(R (R Z7401 u28 28) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u14 14),(R Z4892 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5289,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z5817,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3604,(R Z7689 u28 28),Z3604,Z3604⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z4989 u14 14),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨Z2741,(R Z6794 u82 82),Z2741,Z2741⟩,Z3806⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5094 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z5587 u38 38),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R Z2930 u128 128),(R Z7034 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4451⟩⟩,⟨⟨⟨Z247,(R Z4818 u76 76),Z247,Z247⟩,⟨(R Z1389 u123 123),Z5223,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 Z2351 62),(R Z5710 u38 38),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z7452 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4917 u14 14) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5419,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z5841,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3645,(R Z7762 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5009 u14 14) u38 38),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1861 108),Z5515,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3841⟩,⟨⟨Z1106,(R Z5112 u84 84),Z1106,Z1106⟩,⟨(R u57 Z2102 57),(R Z5606 u38 38),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z7156 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4745 u14 14) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1191,(R (R Z5140 u38 38) u84 84),Z1191,Z1191⟩,⟨(R u108 Z2177 108),Z5639,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3183 62),(R Z7228 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4845 u76 76),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5247 u38 38),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2428 107),(R Z5741 u38 38),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R (R Z7530 u28 28) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4956 u14 14),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1743,Z5444,Z1743,Z1743⟩,⟨Z2651,(R Z6493 u28 28),Z2651,Z2651⟩,Z3733⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5042 u14 14),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1961,(R Z5539 u38 38),Z1961,Z1961⟩,⟨Z2848,Z6889,Z2848,Z2848⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4765 u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1253 57),(R Z5170 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5664,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3321,Z7299,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4866 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u63 63),(R Z5266 u38 38),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2504 u128 128),Z5771,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,(R (R Z7595 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z4975 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z5465,Z1763,Z1763⟩,⟨Z2704,(R Z6754 u28 28),Z2704,Z2704⟩,Z3778⟩,⟨⟨Z1032,(R Z5065 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5567,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2908,(R Z6915 u52 52),Z2908,Z2908⟩,Z4231⟩⟩,⟨⟨⟨Z141,(R (R Z4802 u38 38) u76 76),Z141,Z141⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨Z2325,Z5690,Z2325,Z2325⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z483 90),(R Z4901 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1640,Z5294,Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7716 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u72 Z798 72),(R Z4995 u14 14),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1831,Z5495,Z1831,Z1831⟩,⟨Z2757,Z6806,Z2757,Z2757⟩,Z3825⟩,⟨⟨Z1077,(R Z5098 u84 84),Z1077,Z1077⟩,⟨(R u72 Z2069 72),Z5592,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4491⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4822 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u90 Z1421 90),Z5228,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),(R Z5714 u38 38),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7472 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z551,(R Z4923 u14 14),Z551,Z551⟩,⟨(R u65 Z1698 65),Z5424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),Z5847,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3653,Z7809,Z3653,Z3653⟩⟩,⟨⟨Z871,(R Z5015 u14 14),Z871,Z871⟩,⟨Z1885,Z5519,Z1885,Z1885⟩,⟨(R u126 Z2800 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3860⟩,⟨⟨(R Z1126 u94 94),(R Z5117 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7186 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4749 u14 14) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1200,(R (R Z5144 u38 38) u84 84),Z1200,Z1200⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5645,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7248 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4852 u38 38) u76 76),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u62 Z1504 62),Z5252,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,(R Z5747 u38 38),Z2454,Z2454⟩,⟨Z3512,(R (R Z7566 u52 52) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z683,(R Z4961 u14 14),Z683,Z683⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨(R Z2660 u123 123),(R (R Z6561 u28 28) u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3739⟩,⟨⟨Z973,(R Z5047 u14 14),Z973,Z973⟩,⟨Z1968,Z5545,Z1968,Z1968⟩,⟨(R u127 Z2856 127),Z6893,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4771 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2279 108),Z5668,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4883 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1592 127),Z5272,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2515 57),Z5776,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R Z7630 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4980 u14 14) u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),Z5469,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2715 u84 84),(R Z6777 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3784⟩,⟨⟨Z1046,(R Z5069 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5573,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2916,(R Z6961 u28 28),Z2916,Z2916⟩,Z4321⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4808 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1365 u28 28),Z5214,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5695,Z2336,Z2336⟩,⟨Z3382,(R Z7434 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4908 u14 14) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5300,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2556,Z5828,Z2556,Z2556⟩,⟨Z3618,(R Z7732 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4999 u14 14),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R Z2766 u125 125),(R Z6819 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩,⟨⟨Z1082,(R Z5103 u84 84),Z1082,Z1082⟩,⟨Z2073,Z5596,Z2073,Z2073⟩,⟨(R u57 Z2943 57),Z7074,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4515 u38 38)⟩⟩,⟨⟨⟨Z291,(R (R Z4827 u38 38) u76 76),Z291,Z291⟩,⟨(R (R Z1445 u76 76) u84 84),Z5232,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),(R Z5727 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R (R Z7499 u52 52) u82 82),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4927 u14 14),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5428,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u82 82) u122 122),Z5857,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3670,(R Z7830 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z883,(R Z5019 u14 14),Z883,Z883⟩,⟨(R Z1895 u38 38),Z5525,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z2809 126),(R Z6867 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3864⟩,⟨⟨(R u7 Z1135 7),(R Z5122 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5625,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,Z7194,Z3071,Z3071⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4755 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1222 72),(R Z5150 u84 84),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5653 u38 38),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7255 u28 28) u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4856 u38 38) u76 76),Z387,Z387⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),Z5762,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩,⟨⟨(R Z699 u94 94),(R Z4966 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R Z5454 u38 38),Z1755,Z1755⟩,⟨(R Z2665 u123 123),Z6719,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3757⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5052 u14 14),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1973,Z5549,Z1973,Z1973⟩,⟨Z2888,Z6898,Z2888,Z2888⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4776 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5180 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2300,Z5681,Z2300,Z2300⟩,⟨Z3341,(R Z7375 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z440,(R Z4887 u76 76),Z440,Z440⟩,⟨Z1620,Z5285,Z1620,Z1620⟩,⟨(R u57 Z2522 57),Z5781,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7647 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z764,(R Z4985 u14 14),Z764,Z764⟩,⟨Z1794,Z5482,Z1794,Z1794⟩,⟨Z2719,(R Z6783 u28 28),Z2719,Z2719⟩,Z3792⟩,⟨⟨Z1058,(R Z5089 u84 84),Z1058,Z1058⟩,⟨Z2036,Z5579,Z2036,Z2036⟩,⟨(R Z2925 u128 128),(R Z6994 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4813 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z5218,Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z5702,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z514,(R (R Z4913 u14 14) u84 84),Z514,Z514⟩,⟨(R u1 Z1663 1),Z5307,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),Z5835,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3635,(R (R Z7746 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5005 u14 14) u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R Z5510 u38 38),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2771 u125 125),(R Z6829 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3833⟩,⟨⟨Z1100,(R Z5108 u84 84),Z1100,Z1100⟩,⟨Z2083,(R Z5602 u38 38),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7105 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4539 u38 38)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4833 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1461,Z5237,Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z5732 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R Z7513 u82 82),Z3470,Z3470⟩⟩,⟨⟨(R Z621 u14 14),(R Z4932 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1720,Z5433,Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z5864,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩,⟨⟨Z926,(R Z5032 u14 14),Z926,Z926⟩,⟨(R (R Z1919 u69 69) u103 103),Z5529,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z2816 126),Z6877,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩,⟨⟨(R u7 Z1143 7),(R (R Z5127 u38 38) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z5629,Z2141,Z2141⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7203 u82 82),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4734 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4740 u14 14) u38 38) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R Z5135 u84 84),Z1182,Z1182⟩,⟨Z2171,Z5635,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4839 u76 76),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1485,Z5243,Z1485,Z1485⟩,⟨(R Z2423 u43 43),(R Z5738 u38 38),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R (R Z7525 u28 28) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z644,(R Z4953 u14 14),Z644,Z644⟩,⟨Z1739,Z5440,Z1739,Z1739⟩,⟨Z2645,Z6405,Z2645,Z2645⟩,Z3712⟩,⟨⟨Z958,(R Z5038 u14 14),Z958,Z958⟩,⟨Z1952,(R Z5536 u38 38),Z1952,Z1952⟩,⟨Z2828,Z6886,Z2828,Z2828⟩,Z3879⟩⟩,⟨⟨⟨Z35,(R (R Z4762 u76 76) u84 84),Z35,Z35⟩,⟨Z1235,(R Z5165 u84 84),Z1235,Z1235⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5659 u38 38),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3317,(R Z7285 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),(R Z4863 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1559,(R Z5263 u38 38),Z1559,Z1559⟩,⟨(R u108 Z2491 108),Z5768,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z4972 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,(R Z5460 u38 38),Z1760,Z1760⟩,⟨Z2698,(R Z6738 u28 28),Z2698,Z2698⟩,Z3763⟩,⟨⟨Z1027,(R Z5061 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1984 7),Z5563,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6905,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4209 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5188 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2316,Z5687,Z2316,Z2316⟩,⟨Z3357,(R Z7404 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z472 90),(R Z4896 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5290,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z5818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7690 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R (R Z4991 u14 14) u38 38),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨Z2744,(R Z6795 u82 82),Z2744,Z2744⟩,Z3809⟩,⟨⟨(R Z1074 u69 69),(R Z5095 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2055 u8 8),Z5588,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z2933 57),(R Z7036 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4469 u38 38)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4819 u76 76),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1390 u123 123),(R Z5224 u38 38),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u62 Z2354 62),(R Z5711 u38 38),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z7462,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4918 u14 14) u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5420 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,Z5843,Z2589,Z2589⟩,⟨Z3647,(R Z7774 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5010 u14 14) u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1864 108),Z5516,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2783 62),(R Z6841 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3854⟩,⟨⟨Z1118,(R Z5113 u84 84),Z1118,Z1118⟩,⟨(R Z2105 u43 43),Z5609,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7165 u52 52),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4746 u14 14) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,(R (R Z5141 u38 38) u84 84),Z1193,Z1193⟩,⟨Z2180,Z5640,Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z7242,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4846 u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5248,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),(R Z5743 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3506,(R (R Z7544 u52 52) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z650 u69 69),(R Z4958 u14 14),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1744,Z5446,Z1744,Z1744⟩,⟨Z2652,(R Z6495 u28 28),Z2652,Z2652⟩,Z3735⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5043 u14 14),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1962,(R Z5540 u38 38),Z1962,Z1962⟩,⟨(R Z2851 u63 63),Z6890,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4766 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1254 57),(R Z5172 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5665,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3322,Z7304,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4877 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,Z5269,Z1580,Z1580⟩,⟨Z2507,Z5772,Z2507,Z2507⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R Z4976 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,Z5466,Z1764,Z1764⟩,⟨Z2706,Z6757,Z2706,Z2706⟩,Z3780⟩,⟨⟨Z1038,(R Z5066 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z5568,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2910,Z6920,Z2910,Z2910⟩,Z4235⟩⟩,⟨⟨⟨Z155,(R Z4803 u76 76),Z155,Z155⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨Z2330,Z5691,Z2330,Z2330⟩,⟨Z3375,(R Z7421 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z484,(R (R Z4904 u14 14) u84 84),Z484,Z484⟩,⟨Z1649,Z5295,Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z5824,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7721 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u72 Z799 72),(R Z4996 u14 14),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5496,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2758,(R Z6808 u28 28),Z2758,Z2758⟩,Z3826⟩,⟨⟨Z1078,(R Z5099 u84 84),Z1078,Z1078⟩,⟨Z2070,Z5593,Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z7051 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4501⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4823 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u90 Z1424 90),Z5229,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2382 126),(R Z5715 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,(R Z7481 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z557,(R Z4924 u14 14),Z557,Z557⟩,⟨(R u65 Z1700 65),Z5425,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u82 82) u122 122),Z5848,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3661,(R Z7810 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z876,(R Z5016 u14 14),Z876,Z876⟩,⟨Z1888,(R Z5521 u38 38),Z1888,Z1888⟩,⟨(R u126 Z2803 126),(R Z6847 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3861⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z5119 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2119 121),Z5613,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7191,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4751 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1203 u8 8),(R (R Z5145 u38 38) u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5647,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3207 126),(R Z7249 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4853 u38 38) u76 76),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u62 Z1509 62),Z5253,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,(R Z5748 u38 38),Z2463,Z2463⟩,⟨Z3515,(R Z7568 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z685,(R Z4962 u14 14),Z685,Z685⟩,⟨Z1752,Z5450,Z1752,Z1752⟩,⟨(R Z2661 u123 123),Z6713,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3750⟩,⟨⟨Z976,(R Z5048 u14 14),Z976,Z976⟩,⟨Z1969,Z5546,Z1969,Z1969⟩,⟨(R u127 Z2862 127),Z6894,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4772 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2282 108),Z5669,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3335,Z7324,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4884 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5273,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u57 Z2516 57),Z5777,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R Z7632 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z4981 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z5470,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2716 u84 84),(R Z6779 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3786⟩,⟨⟨Z1049,(R Z5070 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5574,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2917,(R Z6980 u52 52),Z2917,Z2917⟩,Z4329⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4809 u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2339,Z5696,Z2339,Z2339⟩,⟨Z3384,Z7437,Z3384,Z3384⟩⟩,⟨⟨Z493,(R (R Z4909 u14 14) u84 84),Z493,Z493⟩,⟨(R (R Z1656 u94 94) u128 128),Z5301,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,Z5829,Z2560,Z2560⟩,⟨Z3619,(R Z7735 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z5000 u14 14),Z811,Z811⟩,⟨(R u108 Z1852 108),Z5503,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2767 u125 125),Z6824,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩,⟨⟨Z1087,(R (R Z5104 u38 38) u84 84),Z1087,Z1087⟩,⟨(R u72 Z2075 72),(R Z5598 u38 38),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u57 Z2944 57),(R Z7080 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4529 u38 38)⟩⟩,⟨⟨⟨Z292,(R Z4828 u76 76),Z292,Z292⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z5728 u38 38),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R (R Z7502 u28 28) u82 82),Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4929 u14 14),Z615,Z615⟩,⟨Z1706,Z5429,Z1706,Z1706⟩,⟨Z2613,Z5858,Z2613,Z2613⟩,⟨Z3689,(R Z7835 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R Z885 u26 26),(R Z5029 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1902,Z5526,Z1902,Z1902⟩,⟨(R u126 Z2812 126),Z6869,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3866⟩,⟨⟨(R u7 Z1137 7),(R Z5123 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z5626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7199,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4756 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1223,(R Z5151 u84 84),Z1223,Z1223⟩,⟨(R u107 Z2226 107),(R Z5655 u38 38),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7256 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4857 u38 38) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5258 u38 38),Z1554,Z1554⟩,⟨(R Z2478 u64 64),Z5763,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3527,(R Z7586 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R Z701 u94 94),(R Z4967 u14 14),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,(R Z5456 u38 38),Z1756,Z1756⟩,⟨Z2693,Z6720,Z2693,Z2693⟩,Z3759⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5054 u14 14),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1974,Z5559,Z1974,Z1974⟩,⟨Z2894,(R Z6899 u52 52),Z2894,Z2894⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4777 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1279 121),(R Z5181 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2302,Z5682,Z2302,Z2302⟩,⟨Z3351,(R Z7390 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z444,(R Z4889 u76 76),Z444,Z444⟩,⟨(R (R Z1628 u28 28) u64 64),Z5286,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2524 57),Z5783,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R Z7665 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z765,(R Z4986 u14 14),Z765,Z765⟩,⟨(R u107 Z1799 107),Z5485,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,Z6785,Z2731,Z2731⟩,Z3801⟩,⟨⟨Z1067,(R Z5090 u84 84),Z1067,Z1067⟩,⟨Z2038,Z5581,Z2038,Z2038⟩,⟨(R Z2926 u128 128),(R Z6996 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4814 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z5219,Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z5703,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4914 u14 14) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),Z5308,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u52 52),Z5838,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3639,(R Z7749 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5006 u14 14) u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1858 108),Z5511,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2772,Z6834,Z2772,Z2772⟩,Z3835⟩,⟨⟨Z1101,(R Z5109 u84 84),Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R Z5603 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z7126 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4543 u38 38)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4834 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1469,Z5239,Z1469,Z1469⟩,⟨Z2396,(R Z5733 u38 38),Z2396,Z2396⟩,⟨Z3471,(R Z7515 u82 82),Z3471,Z3471⟩⟩,⟨⟨Z625,(R Z4933 u14 14),Z625,Z625⟩,⟨Z1726,Z5436,Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z5869,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3706⟩,⟨⟨Z935,(R Z5033 u14 14),Z935,Z935⟩,⟨(R (R Z1920 u69 69) u103 103),Z5530,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 Z2818 126),(R Z6881 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩,⟨⟨(R u7 Z1145 7),(R Z5128 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z5630,Z2145,Z2145⟩,⟨(R u108 Z3117 108),(R Z7204 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4736 u14 14) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33062 ok33062)
