import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908577555300376) (lf 90117) (lf 90117)) (node (lf 26941189365801) (lf 9150485882748046737466) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068439) (lf 8781442902787499622436) (lf 135804653068439) (lf 135804653068439)) (lf 16510730430)) (node (node (lf 1450125) (lf 981884784794615862) (lf 1450125) (lf 1450125)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (lf 15101206689) (lf 3195179)) (node (node (lf 119857237680274) (lf 837769590141796392) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 7674521149379438624776) (lf 14161633475) (lf 14161633475)) (lf 131956832239816) (lf 3162463)) (node (node (lf 56628540153895) (lf 8855337969871575646252) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436383245) (lf 828750302298767380) (lf 5436383245) (lf 5436383245)) (lf 16175177937) (lf 126454307012619))) (node (node (node (lf 1597603) (lf 1117002666804314136) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 8855491099955487916090) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1071957877524906022) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 10403111059) (lf 1116994972639232058) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 9150666049822886068324) (lf 104466155454634) (lf 104466155454634)) (lf 1876069) (lf 3522871)) (node (node (lf 6375596059) (lf 900825483422728232) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 7453232278088559411208) (lf 56630687899719) (lf 56630687899719)) (lf 1071986469458690250) (lf 3506533)) (node (node (lf 1333091880732508196) (lf 9150666019036560490540) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583965257) (lf 7453223278585886048278) (lf 7583965257) (lf 7583965257)) (lf 2023603) (lf 1035951066443415563))) (node (node (node (lf 11074183301) (lf 1117019159478976536) (lf 11074183301) (lf 11074183301)) (node (lf 12349489316) (lf 8486511185782886891584) (lf 12349489316) (lf 12349489316)) (node (lf 1810525) (lf 909834889216999492) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 30238650343447) (lf 1080973872201597000) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575611) (lf 792724801734443046) (lf 12953575611) (lf 12953575611)) (lf 13208400242012121219142) (lf 3547567)) (node (node (lf 123158188531868) (lf 1008926169741606952) (lf 123158188531868) (lf 123158188531868)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (lf 16175177963) (lf 3375473)) (node (node (lf 1417261) (lf 8855337975369133785142) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7305793441184017317910) (lf 14430134419) (lf 14430134419)) (lf 16712130775) (lf 126454307012632))) (node (node (node (lf 13422895236) (lf 819749700650844204) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 8634058121173113978952) (lf 105015777091751) (lf 105015777091751)) (lf 15101321435) (lf 3326235)) (node (node (lf 18143619768329) (lf 1053965468576858208) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272032) (lf 7674476113383164837896) (lf 106115624272032) (lf 106115624272032)) (lf 135805726941351) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 7379535393577343860780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712329) (lf 828744804203675660) (lf 1712329) (lf 1712329)) (lf 13503516619794991923246) (lf 3449251)) (node (node (lf 792728653582860428) (lf 8855473083357955145782) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 855785095008075808) (lf 52232641372183) (lf 52232641372183)) (lf 1007707) (lf 837764092583575576)))) (node (node (node (node (lf 155659) (lf 1080966172666970136) (lf 155659) (lf 155659)) (node (lf 35737416605737) (lf 8265123232001670463546) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761481) (lf 828755801064947750) (lf 1761481) (lf 1761481)) (lf 3162371)) (node (node (lf 1712265) (lf 1053942378832674870) (lf 1712265) (lf 1712265)) (node (lf 1531963) (lf 9150621006130030886998) (lf 1531963) (lf 1531963)) (lf 7181475939) (lf 3391789)) (node (node (lf 88521223397517) (lf 1026920777309929512) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899512387) (lf 6493974564656153624584) (lf 4899512387) (lf 4899512387)) (lf 1925227) (lf 3318163)) (node (node (lf 88859811120685952419553286) (lf 8265123224305089069100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 936849887495585812) (lf 5436465223) (lf 5436465223)) (lf 1085498367919390896) (lf 126450682626059))) (node (node (node (lf 1409359877) (lf 1117010363385823256) (lf 1409359877) (lf 1409359877)) (node (lf 1532083) (lf 8043681241621995257920) (lf 1532083) (lf 1532083)) (node (lf 104576584825607806998102042) (lf 8781532975879558823974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 14161240211) (lf 1008911880117026880) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 720658412006014998) (lf 4094124077) (lf 4094124077)) (lf 13134604257418382180388) (lf 3473723)) (node (node (lf 1318945) (lf 1116998268757737512) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 882806691161735176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071985919098699946) (lf 3424615)) (node (node (lf 90067113590792198824411146) (lf 8486340043499488362550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206729) (lf 7231871356900223533078) (lf 15101206729) (lf 15101206729)) (lf 135255098540210) (lf 1080990361923141643))) (node (node (node (lf 73735) (lf 100066027552808) (lf 73735) (lf 73735)) (node (lf 12349374612) (lf 9150611986836148224064) (lf 12349374612) (lf 12349374612)) (node (lf 15101305051) (lf 1071965575314260038) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 1026938373254447190) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 101166881873968) (lf 1581121) (lf 1581121)) (lf 15504007367) (lf 3342661)) (node (node (lf 2886000675) (lf 1035951066443415592) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154248) (lf 828743704692031500) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16175177901) (lf 3482023)) (node (node (lf 33538124898341) (lf 8486466144289054965814) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728709) (lf 7674755344256643710998) (lf 1728709) (lf 1728709)) (lf 2023607) (lf 94560953106456))) (node (node (node (lf 614411) (lf 963864888726962220) (lf 614411) (lf 614411)) (node (lf 135802102669463) (lf 8634085142770878251080) (lf 135802102669463) (lf 135802102669463)) (lf 1843297) (lf 3277089)) (node (node (lf 1261025489527685128) (lf 1080989265364385892) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4765294659) (lf 7231790284410349322248) (lf 4765294659) (lf 4765294659)) (lf 16175128805) (lf 3244369)) (node (node (lf 55528088969221) (lf 8855274919476792344620) (lf 55528088969221) (lf 55528088969221)) (node (lf 7181393995) (lf 6493992581253686394892) (lf 7181393995) (lf 7181393995)) (lf 16040943847) (lf 3187075)) (node (node (lf 1062946280693858444) (lf 7379562422871689527354) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134471) (lf 1071957877122252832) (lf 14430134471) (lf 14430134471)) (lf 1007677) (lf 981879282806915096)))) (node (node (node (node (lf 548883) (lf 1053947873035026456) (lf 548883) (lf 548883)) (node (lf 11215908654132681343016) (lf 9150566947541339553850) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1843401) (lf 7453277330577507614758) (lf 1843401) (lf 1843401)) (lf 3326211)) (node (node (lf 936845490254872712) (lf 900822190525055034) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 94905178124558541550665754) (lf 9150621008329054142554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789635) (lf 3211569)) (node (node (lf 990878240020267148) (lf 864793387331960872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 7453205256490795139080) (lf 125907571876035) (lf 125907571876035)) (lf 109412288176133265261412394) (lf 3440993)) (node (node (lf 15436406946) (lf 9150593961442522431532) (lf 15436406946) (lf 15436406946)) (node (lf 6375989323) (lf 828747003898052630) (lf 6375989323) (lf 6375989323)) (lf 974947) (lf 900825483422728203))) (node (node (node (lf 2483134469) (lf 1117012562409111576) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 8633977051981774651456) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 936849888971980842) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 10537312403) (lf 1080969474155085888) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244527) (lf 747685507328426016) (lf 35738356244527) (lf 35738356244527)) (lf 125909316706469) (lf 3309887)) (node (node (lf 1297071879269629976) (lf 1026930672914726952) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 127008023044291) (lf 7305793433487435923464) (lf 127008023044291) (lf 127008023044291)) (lf 893035) (lf 3391851)) (node (node (lf 129204227498147) (lf 7379562420672666271798) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 828755799991205910) (lf 1728595) (lf 1728595)) (lf 8121147495) (lf 100066027552792))) (node (node (node (lf 1122313) (lf 117658213859368) (lf 1122313) (lf 1122313)) (node (lf 65425170161703) (lf 8043744296414825070664) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101304989) (lf 7674755370644922777670) (lf 15101304989) (lf 15101304989)) (lf 3408153)) (node (node (lf 118209782145171) (lf 1008926173768187994) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 114361558327376) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16040911015) (lf 3260743)) (node (node (lf 11476967587) (lf 1117024657037197352) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 7453151215494289850380) (lf 14027399367) (lf 14027399367)) (lf 62129856929895) (lf 3391859)) (node (node (lf 33538393350157) (lf 8265123229802647207990) (lf 33538393350157) (lf 33538393350157)) (node (lf 14161584277) (lf 7231862355198526914592) (lf 14161584277) (lf 14161584277)) (lf 2039929) (lf 109955994943512))) (node (node (node (lf 94568470126724) (lf 1035922482765021228) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802505322647) (lf 8855464086054305038408) (lf 135802505322647) (lf 135802505322647)) (lf 1585320401457348640) (lf 3227943)) (node (node (lf 10404368998033136959498) (lf 1080992563899269226) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6644359235) (lf 5682272789415183171592) (lf 6644359235) (lf 6644359235)) (lf 16175128777) (lf 3408215)) (node (node (lf 11611185285) (lf 8855301941074556616748) (lf 11611185285) (lf 11611185285)) (node (lf 15705137346) (lf 7674638245168773726220) (lf 15705137346) (lf 15705137346)) (lf 1657386792662171728) (lf 3416479)) (node (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 16577650887) (lf 7305658340891777351716) (lf 16577650887) (lf 16577650887)) (lf 14020074998952721350716) (lf 1116987273641295896)))) (node (node (node (node (lf 1335429) (lf 1026930672914726936) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 8634103149472806371386) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354475983048) (lf 891813892429758502) (lf 136354475983048) (lf 136354475983048)) (lf 3514795)) (node (node (lf 10134659219) (lf 1026922980091658298) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 9150666047623862812768) (lf 105015911276715) (lf 105015911276715)) (lf 15504007331) (lf 3309875)) (node (node (lf 4228128799) (lf 1008908577555300392) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 7231862342004387381256) (lf 125907571875973) (lf 125907571875973)) (lf 131407411962059) (lf 3375461)) (node (node (lf 26940786663461) (lf 8855473077860397006892) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 6272631657866327261206) (lf 7449862223) (lf 7449862223)) (lf 1007667) (lf 981894675969933323))) (node (node (node (lf 13221568645) (lf 1080987063388209176) (lf 13221568645) (lf 13221568645)) (node (lf 12416606373) (lf 8412679173491640680512) (lf 12416606373) (lf 12416606373)) (node (lf 999920078253867210) (lf 936849889374634032) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260687)) (node (node (lf 1220741) (lf 1008916278163537992) (lf 1220741) (lf 1220741)) (node (lf 11732417495893935505438) (lf 936836691275677728) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 130307497435301) (lf 3408193)) (node (node (lf 12953329821) (lf 1008923970718318632) (lf 12953329821) (lf 12953329821)) (node (lf 126458200129735) (lf 7674755336560062316552) (lf 126458200129735) (lf 126458200129735)) (lf 7584194605) (lf 3539307)) (node (node (lf 128654404575394) (lf 8265042165009354391606) (lf 128654404575394) (lf 128654404575394)) (node (lf 1728707) (lf 891813891356016662) (lf 1728707) (lf 1728707)) (lf 7986798647) (lf 117658213859352))) (node (node (node (lf 9740061028098481635332) (lf 126454307012648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437512780695877238806) (lf 8634040106774604464200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 105784551419033653416149022) (lf 3162395)) (node (node (lf 14362787991) (lf 1080983767806247002) (lf 14362787991) (lf 14362787991)) (node (lf 106115691323553) (lf 6051162634893771505672) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526599) (lf 3490121)) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 6051207673089068548108) (lf 14027399365) (lf 14027399365)) (lf 62129856897071) (lf 3252619)) (node (node (lf 97318390292645) (lf 9150593966940080570422) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832672917) (lf 7231871362397781671968) (lf 14832672917) (lf 14832672917)) (lf 25233924212) (lf 126450682626072))) (node (node (node (lf 647215) (lf 837769596718497846) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 9150639012831959007304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321425) (lf 3375401)) (node (node (lf 120407060603027) (lf 900814488306286632) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 828744803935240200) (lf 15235326147) (lf 15235326147)) (lf 16711983305) (lf 3391835)) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 7674737324360576057356) (lf 5436432397) (lf 5436432397)) (lf 16175194349) (lf 3539325)) (node (node (lf 4228243495) (lf 8412616119798322495546) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631447) (lf 7010555471708161441828) (lf 122609976631447) (lf 122609976631447)) (lf 16577847487) (lf 864793387331960856))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217816) (lf 155653) (lf 155653)) (node (lf 35737416622125) (lf 8265105217603160948794) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 7674737337554715590692) (lf 135804116066455) (lf 135804116066455)) (lf 16510599358)) (node (node (lf 1712269) (lf 1008906382558887990) (lf 1712269) (lf 1712269)) (node (lf 136902151184567) (lf 8855446079352376918102) (lf 136902151184567) (lf 136902151184567)) (lf 1013431976714698912) (lf 3244331)) (node (node (lf 119859250954395) (lf 864791188308672552) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235375299) (lf 8781325793804024987656) (lf 15235375299) (lf 15235375299)) (lf 136354878750920) (lf 3211615)) (node (node (lf 56628540203047) (lf 8265105209906579554348) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529741) (lf 7231844334202947633172) (lf 7315529741) (lf 7315529741)) (lf 16175177905) (lf 131951865233419))) (node (node (node (lf 106663500726404) (lf 1008923970718318616) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959873587) (lf 9150639005135377612858) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 7231979452087373643814) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 12013723795) (lf 900825489059938368) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 9150666053121420951658) (lf 104466155454618) (lf 104466155454618)) (lf 13134604257418382426180) (lf 3359035)) (node (node (lf 4228112407) (lf 963875879145439272) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 7674593206973476683784) (lf 56630687883331) (lf 56630687883331)) (lf 1071986469458690218) (lf 3539301)) (node (node (lf 1333091880732491784) (lf 7379535399074901999670) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7584096337) (lf 7674584207470803320854) (lf 7584096337) (lf 7584096337)) (lf 1859795) (lf 1053965465221333003))) (node (node (node (lf 13221666949) (lf 1117021358502264856) (lf 13221666949) (lf 13221666949)) (node (lf 12349489300) (lf 8634085138372831739968) (lf 12349489300) (lf 12349489300)) (node (lf 6510321755) (lf 936856486981271620) (lf 6510321755) (lf 6510321755)) (lf 3227925)) (node (node (lf 47830836387863) (lf 1117002669220626504) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575607) (lf 792724802137096230) (lf 12953575607) (lf 12953575607)) (lf 13208400242012121219110) (lf 3178821)) (node (node (lf 1335331) (lf 1080983764853276712) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 6124985642184786214924) (lf 44535120453641) (lf 44535120453641)) (lf 15906726117) (lf 3408241)) (node (node (lf 26941055131685) (lf 9150485880549023481910) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 7453367393773962166294) (lf 14698569923) (lf 14698569923)) (lf 16712130743) (lf 128653330300952))) (node (node (node (lf 106507) (lf 837764099160358956) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 8855419050058031251528) (lf 105015777091735) (lf 105015777091735)) (lf 15101321431) (lf 3178785)) (node (node (lf 18143619751945) (lf 1080987066341130336) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624206496) (lf 6124985639985762959368) (lf 106115624206496) (lf 106115624206496)) (lf 131407143297191) (lf 3490125)) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 1646729) (lf 7231799293808627335180) (lf 1646729) (lf 1646729)) (lf 132507192090855) (lf 3473785)) (node (node (lf 1062946280693907620) (lf 9150620988537844842550) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 65426780905495) (lf 882806692772347936) (lf 65426780905495) (lf 65426780905495)) (lf 1007675) (lf 864785690750451736)))) (node (node (node (node (lf 286731) (lf 1116994970222805016) (lf 286731) (lf 286731)) (node (lf 62125695672361) (lf 8412697184591615311930) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040023) (lf 828759099599880230) (lf 2040023) (lf 2040023)) (lf 3187075)) (node (node (lf 1450145) (lf 1080963976596946998) (lf 1450145) (lf 1450145)) (node (lf 34638710399019) (lf 9150666042126304673878) (lf 34638710399019) (lf 34638710399019)) (lf 7181492323) (lf 3457325)) (node (node (lf 121506840682651) (lf 1035927976698888232) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778593349) (lf 828750301493461000) (lf 6778593349) (lf 6778593349)) (lf 61030076604459) (lf 3342687)) (node (node (lf 88859811120685952352403462) (lf 8855419034664868462636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 7453367392674450538516) (lf 6376005711) (lf 6376005711)) (lf 1007733) (lf 1035922479140667403))) (node (node (node (lf 2483101701) (lf 1008926169741606936) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 8265042170506912530496) (lf 1466531) (lf 1466531)) (node (lf 122610379350227) (lf 7453376409769309945894) (lf 122610379350227) (lf 122610379350227)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1026926278626541632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 101165137092630) (lf 4362575917) (lf 4362575917)) (lf 15906676963) (lf 3506491)) (node (node (lf 35736342749209) (lf 963880277192015912) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768226848774) (lf 891813890416492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941613) (lf 3457383)) (node (node (lf 90068884478223274941366282) (lf 8633913996089433210934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948553) (lf 7453232285785140805654) (lf 16174948553) (lf 16174948553)) (lf 991349) (lf 1117019159478976523))) (node (node (node (lf 188423) (lf 102265050841128) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 8855491103254022799424) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 936859785516154954) (lf 1810651) (lf 1810651)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 1035945572509204566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 101166881923120) (lf 35738356162593) (lf 35738356162593)) (lf 15504007335) (lf 3162439)) (node (node (lf 3422871587) (lf 1053965465221333032) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614661) (lf 7010429357724455305228) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909) (lf 3506545)) (node (node (lf 24741897609229) (lf 8634040096878999814198) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728661) (lf 828753601236353050) (lf 1728661) (lf 1728661)) (lf 16577781975) (lf 100059182333976))) (node (node (node (lf 1155085) (lf 981879287236476972) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 9150593976835685220424) (lf 105015642841255) (lf 105015642841255)) (lf 53332689952801) (lf 3326241)) (node (node (lf 1261025489527668744) (lf 1117018062383415396) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5570601027) (lf 7305577260705321746440) (lf 5570601027) (lf 5570601027)) (lf 16711999717) (lf 3260753)) (node (node (lf 10773096719422698307588) (lf 9150422824656682041388) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 828753600296828940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131957436268774) (lf 3219847)) (node (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 14430134423) (lf 6494001601647080685604) (lf 14430134423) (lf 14430134423)) (lf 893021) (lf 1008900880973791256)))) (node (node (node (node (lf 548899) (lf 1080969471201902616) (lf 548899) (lf 548899)) (node (lf 11216124826914795126824) (lf 8486511182484352008250) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2040033) (lf 7674638259462424887334) (lf 2040033) (lf 2040033)) (lf 3350935)) (node (node (lf 1204243) (lf 963872585308356666) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 8634103170363527299168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15369789603) (lf 3244337)) (node (node (lf 990879889489035404) (lf 900822184887795752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 7674566185375712411656) (lf 15369543875) (lf 15369543875)) (lf 109412288167125515646877738) (lf 3490145)) (node (node (lf 126456052375714) (lf 8634103141776224976940) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 6051252714582900473878) (lf 7449731147) (lf 7449731147)) (lf 974899) (lf 1035933474257109003))) (node (node (node (lf 4630814725) (lf 1026943867054456856) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8855337980866691924032) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 1071957877793341482) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 1220755) (lf 1116998271174115392) (lf 1220755) (lf 1220755)) (node (lf 35738356211759) (lf 792721503602212896) (lf 35738356211759) (lf 35738356211759)) (lf 15906676933) (lf 3326271)) (node (node (lf 1297089471455674392) (lf 1053952271081603112) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 117661167575234) (lf 7453367386077380771848) (lf 117661167575234) (lf 117661167575234)) (lf 7315742765) (lf 3441003)) (node (node (lf 129205167038635) (lf 8265006136212335362102) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 7674611229068567592982) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 102265050841112))) (node (node (node (lf 22541666164741) (lf 119857237147688) (lf 22541666164741) (lf 22541666164741)) (node (lf 11437260579116744491030) (lf 8265105225299742343240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1810589) (lf 3424537)) (node (node (lf 12215050386) (lf 1026940572277702746) (lf 12215050386) (lf 12215050386)) (node (lf 1441187618913386528) (lf 936857582399258694) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 16577781959) (lf 3293511)) (node (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 7674512144379207122956) (lf 1646791) (lf 1646791)) (lf 62129856929871) (lf 3424627)) (node (node (lf 90673421238059478307651620) (lf 8855419040162426601526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1810629) (lf 7453223284083444187168) (lf 1810629) (lf 1810629)) (lf 206716307161204) (lf 119852807553048))) (node (node (node (lf 253963) (lf 1053936881274535980) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 8855473093253559795784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600452128) (lf 3260711)) (node (node (lf 10404369013426501148682) (lf 1117021360918298730) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13356277955) (lf 5903633718300100444168) (lf 13356277955) (lf 13356277955)) (lf 16711999689) (lf 3424599)) (node (node (lf 15369347237) (lf 9150449846254446313516) (lf 15369347237) (lf 15369347237)) (node (lf 15705260235) (lf 882806691430170636) (lf 15705260235) (lf 15705260235)) (lf 1657386792662171696) (lf 3441021)) (node (node (lf 3154468903) (lf 7896107285733515526202) (lf 3154468903) (lf 3154468903)) (node (lf 14430036119) (lf 7453232293481722200100) (lf 14430036119) (lf 14430036119)) (lf 1941725) (lf 900819985864507416)))) (node (node (node (node (lf 1597573) (lf 1035937872303685656) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 9150611983537613340730) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 909828290939273254) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 10403094675) (lf 1035930179346415674) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 9150621013826612281444) (lf 105015911276699) (lf 105015911276699)) (lf 15772442819) (lf 3359031)) (node (node (lf 6375612447) (lf 1035930175722176552) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 7674584199774221926408) (lf 15369543813) (lf 15369543813)) (lf 131407411962027) (lf 3391845)) (node (node (lf 22542605918217) (lf 9150620983040286703660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 6493992586751244533782) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586) (lf 1035937872303685643))) (node (node (node (lf 10000375941) (lf 1117015860944044056) (lf 10000375941) (lf 10000375941)) (node (lf 12416606357) (lf 8265123235300205346880) (lf 12416606357) (lf 12416606357)) (node (lf 999920078253867162) (lf 7674755358550294872112) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 1237015) (lf 1026930676673052744) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 936836691678330912) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1062975421309026468) (lf 3440961)) (node (node (lf 15100813469) (lf 1026938369496236072) (lf 15100813469) (lf 15100813469)) (node (lf 126458200121538) (lf 5534689831825006821388) (lf 126458200121538) (lf 126458200121538)) (lf 893029) (lf 3285391)) (node (node (lf 128655344107691) (lf 8412616117599299239990) (lf 128655344107691) (lf 128655344107691)) (node (lf 1728659) (lf 936849887629803542) (lf 1728659) (lf 1728659)) (lf 7986667575) (lf 119857237147672))) (node (node (node (lf 9740205143286557491204) (lf 128653330300968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512784544503480342) (lf 8855401035659521736776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12913153249393756454942) (lf 3195163)) (node (node (lf 117659959222418) (lf 1117012564825276506) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115288670369) (lf 6124949611188743929864) (lf 106115288670369) (lf 106115288670369)) (lf 131407143526567) (lf 3195211)) (node (node (lf 15235080355) (lf 8855256905078282829868) (lf 15235080355) (lf 15235080355)) (node (lf 1646789) (lf 6124994649384040972300) (lf 1646789) (lf 1646789)) (lf 110620845065368920025317422) (lf 3375481)) (node (node (lf 95119232770189) (lf 8634103147273783115830) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960373522580) (lf 7453232291282698944544) (lf 120960373522580) (lf 120960373522580)) (lf 2040055) (lf 128649974317080))) (node (node (node (lf 9961593105864873558022) (lf 864791194482769974) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 9076653869361651826838) (lf 9150666034429723279432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321377) (lf 3424553)) (node (node (lf 120409073885339) (lf 1053936877918584872) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (lf 16712081609) (lf 3440987)) (node (node (lf 30239321546787) (lf 8412616112101741101100) (lf 30239321546787) (lf 30239321546787)) (node (lf 5033730061) (lf 828744804740546580) (lf 5033730061) (lf 5033730061)) (lf 132507192107217) (lf 3383707)) (node (node (lf 7449468967) (lf 8486403096093294919738) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 7231916400593078714404) (lf 118211661586583) (lf 118211661586583)) (lf 16577716415) (lf 900822184887795736))))) (node (node (node (node (node (lf 286725) (lf 1035930175722176536) (lf 286725) (lf 286725)) (node (lf 62125695688745) (lf 8634040099078023069754) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 8781541981979301953572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 15973728446)) (node (node (lf 1319049) (lf 1026920781068402742) (lf 1319049) (lf 1319049)) (node (lf 16711688377) (lf 9150593984532266614870) (lf 16711688377) (lf 16711688377)) (lf 1859683) (lf 3260715)) (node (node (lf 119859250946194) (lf 900819985864507432) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 5903651732698609958920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136355549855944) (lf 3244383)) (node (node (lf 88858040197222780681601030) (lf 8855401020266358947884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285802479628) (lf 7305631310497920057364) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 132507057660081) (lf 100059182333963))) (node (node (node (lf 1089541) (lf 1026938369496236056) (lf 1089541) (lf 1089541)) (node (lf 11289668611578869858322) (lf 9150666026733141884986) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 7305793449980110340134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 14161207443) (lf 963875883843240000) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 666609718516678668) (lf 102816283967642) (lf 102816283967642)) (lf 13134604257418382426148) (lf 3391803)) (node (node (lf 6375596055) (lf 1008911876090232872) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071986469458493610) (lf 3359079)) (node (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 6272640665065582018582) (lf 62128917192777) (lf 62128917192777)) (lf 1859763) (lf 1035953265466703883))) (node (node (node (lf 13221798021) (lf 1117024657037197336) (lf 13221798021) (lf 13221798021)) (node (lf 101167016476820) (lf 8855446067257749012544) (lf 101167016476820) (lf 101167016476820)) (node (lf 761947) (lf 1071964475802632260) (lf 761947) (lf 761947)) (lf 3277077)) (node (node (lf 47832447000599) (lf 981902376980660310) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 101166210785318) (lf 12819325111) (lf 12819325111)) (lf 13208400238163494748198) (lf 3195205)) (node (node (lf 2617548835) (lf 1117012562409111592) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 6272559594774731063308) (lf 44535120437257) (lf 44535120437257)) (lf 15906726061) (lf 3441009)) (node (node (lf 33538393350187) (lf 8043744286519220420662) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 7674728322658879438870) (lf 14698569875) (lf 14698569875)) (lf 2023655) (lf 131951865233432))) (node (node (node (lf 221195) (lf 864785696924631084) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 9150566955237920948296) (lf 101717107859607) (lf 101717107859607)) (lf 14967070935) (lf 3211553)) (node (node (lf 1261025489527685140) (lf 1117015863360159840) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115221553312) (lf 6493920521460625080328) (lf 106115221553312) (lf 106115221553312)) (lf 135805189808295) (lf 3539277)) (node (node (lf 55528088969251) (lf 8264979109117012951084) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 7453160222693544607756) (lf 1663051) (lf 1663051)) (lf 16175194347) (lf 3506553)) (node (node (lf 1062946280693907596) (lf 8855491097756464660534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104422856248672278) (lf 891813892027105312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1007725) (lf 900814488306286616)))) (node (node (node (node (lf 548875) (lf 900825483422728216) (lf 548875) (lf 548875)) (node (lf 62126769446957) (lf 8634058113476532584506) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950551) (lf 7231916401692590342182) (lf 16711950551) (lf 16711950551)) (lf 3195139)) (node (node (lf 1712289) (lf 1116992773615976502) (lf 1712289) (lf 1712289)) (node (lf 34638576050203) (lf 8486511200076538052698) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3522861)) (node (node (lf 720662262378037388) (lf 1080963973643681832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 7231844327605877866504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 109412288176133265261609034) (lf 3375457)) (node (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 7674728321559367811092) (lf 7449747535) (lf 7449747535)) (lf 958563) (lf 1035927976698888203))) (node (node (node (lf 4630585349) (lf 1026940568519524376) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 8412616123096857378880) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 891813892698193962) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 1220629) (lf 1035933477881299008) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 882787998591647766) (lf 1564735) (lf 1564735)) (lf 15369789637) (lf 3162431)) (node (node (lf 53330676293663) (lf 981894675969933352) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 936849886690279432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584194667) (lf 3539303)) (node (node (lf 90068884532267569981440010) (lf 8855274924974350483510) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079633) (lf 7674593214670058078230) (lf 16175079633) (lf 16175079633)) (lf 958565) (lf 10469310488))) (node (node (node (lf 319495) (lf 105563585773608) (lf 319495) (lf 319495)) (node (lf 34638307680295) (lf 9150639008433912496192) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853149) (lf 1071971072872398928) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 84023517546408279848181766) (lf 1080981568782991446) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047702576) (lf 936845487368699952) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577847527) (lf 3211591)) (node (node (lf 6644097059) (lf 1080987063388209192) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 7231790286609372577804) (lf 13490512069) (lf 13490512069)) (lf 1080994218402152620) (lf 3539313)) (node (node (lf 33538393350181) (lf 8855401025763917086774) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832787653) (lf 936849887898239002) (lf 14832787653) (lf 14832787653)) (lf 16577781943) (lf 102258474024984))) (node (node (node (lf 1206988890263601156) (lf 1008900885000749100) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015642841239) (lf 8486529204579442917448) (lf 105015642841239) (lf 105015642841239)) (lf 53332555735073) (lf 3195173)) (node (node (lf 1269787) (lf 1053968767111741542) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 7674512142180183867400) (lf 5033746499) (lf 5033746499)) (lf 15504023753) (lf 3342673)) (node (node (lf 11611185315) (lf 7379562415175108132908) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 7453232280287582666764) (lf 129207314768067) (lf 129207314768067)) (lf 1974385) (lf 3375485)) (node (node (lf 3288719399) (lf 8265006138411358617658) (lf 3288719399) (lf 3288719399)) (node (lf 14967038151) (lf 828753601907441700) (lf 14967038151) (lf 14967038151)) (lf 892989) (lf 1053936877918584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880277192015896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124835161333678120) (lf 8634085135074296856634) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 2040009) (lf 855785095410728998) (lf 2040009) (lf 2040009)) (lf 3449251)) (node (node (lf 1543675923) (lf 981886983817871418) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 9150612004428334268512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15772475619) (lf 3260721)) (node (node (lf 2214846491) (lf 963872580610506792) (lf 2214846491) (lf 2214846491)) (node (lf 15369576645) (lf 8781370829800298774536) (lf 15369576645) (lf 15369576645)) (lf 131407546245323) (lf 3514795)) (node (node (lf 15436529831) (lf 8855464070661142249516) (lf 15436529831) (lf 15436529831)) (node (lf 6375989319) (lf 828750302432985110) (lf 6375989319) (lf 6375989319)) (lf 1007715) (lf 963880277192015879))) (node (node (node (lf 10000343173) (lf 1035951066443415576) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 9150485886046581620800) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 882806693846089776) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 10537312389) (lf 963880281889751112) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211743) (lf 101165808181280) (lf 35738356211743) (lf 35738356211743)) (lf 15906676901) (lf 3350935)) (node (node (lf 1297089473536073758) (lf 1080973869248479272) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 126457260597442) (lf 7674728314962298044424) (lf 126457260597442) (lf 126457260597442)) (lf 7584194661) (lf 3457387)) (node (node (lf 129205167022243) (lf 7896107283534492270646) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761491) (lf 828759098526138390) (lf 1761491) (lf 1761491)) (lf 8121147447) (lf 105563585773592))) (node (node (node (lf 40133852209157) (lf 123155772080168) (lf 40133852209157) (lf 40133852209157)) (node (lf 11437512784544503578662) (lf 8412679177889687191624) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1826911) (lf 3490073)) (node (node (lf 14362534034) (lf 1035947771532460122) (lf 14362534034) (lf 14362534034)) (node (lf 106115691389105) (lf 999913474740699216) (lf 106115691389105) (lf 106115691389105)) (lf 16577781927) (lf 3342663)) (node (node (lf 15235063971) (lf 7379517379178834346028) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 8191020978444014092300) (lf 13490512009) (lf 13490512009)) (lf 62129856929839) (lf 3506547)) (node (node (lf 90673421238059478307651596) (lf 9150566945342316298294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1810581) (lf 7674584212968361459744) (lf 1810581) (lf 1810581)) (lf 206716307161204) (lf 123151745089560))) (node (node (node (lf 385055) (lf 1080958479038808108) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 9150620998433449492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457250336) (lf 3309863)) (node (node (lf 85232590957989897410068490) (lf 1117024659453182064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 6272568599774962565128) (lf 13624713411) (lf 13624713411)) (lf 16712081637) (lf 3490135)) (node (node (lf 15369281669) (lf 7896107278036934131756) (lf 15369281669) (lf 15369281669)) (node (lf 128657491845314) (lf 909828289194442764) (lf 128657491845314) (lf 128657491845314)) (lf 13577312605488510795824) (lf 3473789)) (node (node (lf 4228243499) (lf 8043681238323460374586) (lf 4228243499) (lf 4228243499)) (node (lf 16577650839) (lf 7674593222366639472676) (lf 16577650839) (lf 16577650839)) (lf 1933532) (lf 1008906378532012056)))) (node (node (node (node (lf 1335443) (lf 1053952271081603096) (lf 1335443) (lf 1335443)) (node (lf 16174817457) (lf 8855473085556978401338) (lf 16174817457) (lf 16174817457)) (node (lf 51133398278219) (lf 936849888703545382) (lf 51133398278219) (lf 51133398278219)) (lf 3383707)) (node (node (lf 12013707411) (lf 1053944577855930426) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 8855491123045232099428) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 3408183)) (node (node (lf 2080595991) (lf 1053944574500093992) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 828753600028393480) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407411765419) (lf 3424613)) (node (node (lf 26940786663433) (lf 8855491092258906521644) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 828752501456273430) (lf 62127843434569) (lf 62127843434569)) (lf 2023651) (lf 1035945568885194763))) (node (node (node (lf 11074117765) (lf 1117018059967332376) (lf 11074117765) (lf 11074117765)) (node (lf 12013838485) (lf 8412697187890150195264) (lf 12013838485) (lf 12013838485)) (node (lf 999920078253801626) (lf 936853188446388286) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326223)) (node (node (lf 30238247673875) (lf 1035937875927810120) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732412989545260630046) (lf 1071944680499691552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1892455) (lf 3473729)) (node (node (lf 123708011454621) (lf 1080981565829988392) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 5682263784414951669772) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 3309935)) (node (node (lf 1053944578930204834) (lf 8486403093894271664182) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698602707) (lf 999900282413105174) (lf 14698602707) (lf 14698602707)) (lf 2040055) (lf 123155772080152))) (node (node (node (lf 9740205152082650513412) (lf 131951865233448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 8265123239698251857992) (lf 101717107957927) (lf 101717107957927)) (lf 12913153249393488019486) (lf 3244315)) (node (node (lf 18143619768341) (lf 1026943870812586080) (lf 18143619768341) (lf 18143619768341)) (node (lf 869299194036617376) (lf 7231754255613330292744) (lf 869299194036617376) (lf 869299194036617376)) (lf 127008828350631) (lf 3342667)) (node (node (lf 12013887651) (lf 9150404810258172526636) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 6272568601973985820684) (lf 13490495625) (lf 13490495625)) (lf 13503521126143666798638) (lf 3408249)) (node (node (lf 130303739125925) (lf 8855464076158700388406) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 7674593220167616217120) (lf 1761367) (lf 1761367)) (lf 2039993) (lf 131948911853592))) (node (node (node (lf 1155209) (lf 900819991501799478) (lf 1155209) (lf 1155209)) (node (lf 9076653868811560468630) (lf 8265123247394833252438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305041) (lf 3457321)) (node (node (lf 120409073868947) (lf 1080958476085461032) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (lf 1117024664420122824) (lf 3473755)) (node (node (lf 56627600613411) (lf 8486403088396713525292) (lf 56627600613411) (lf 56627600613411)) (node (lf 6241787973) (lf 7231799298206673846292) (lf 6241787973) (lf 6241787973)) (lf 16175194321) (lf 10469179403)) (node (node (lf 7449600047) (lf 8633977048683239768122) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068487) (lf 7305703376888051138596) (lf 135804653068487) (lf 135804653068487)) (lf 16040845503) (lf 963872580610506776))))) (node (node (node (node (node (lf 548869) (lf 1053944574500093976) (lf 548869) (lf 548869)) (node (lf 62126769446959) (lf 9150548933142830039098) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843415) (lf 8781587017975575740452) (lf 1843415) (lf 1843415)) (lf 135255903944894)) (node (node (lf 1450121) (lf 1035927980323160118) (lf 1450121) (lf 1450121)) (node (lf 136352328261814) (lf 9150611998930776129622) (lf 136352328261814) (lf 136352328261814)) (lf 6913040483) (lf 3309867)) (node (node (lf 88521223397525) (lf 1008906378532012072) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 6272613635771236352008) (lf 1613893) (lf 1613893)) (lf 136355549839560) (lf 3277151)) (node (node (lf 88859811084653856798556166) (lf 9150548925446248644652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 828753600833699860) (lf 5436465227) (lf 5436465227)) (lf 16174948529) (lf 109955994943499))) (node (node (node (lf 872488965) (lf 1080981565829988376) (lf 872488965) (lf 872488965)) (node (lf 1499315) (lf 7896107289032050409536) (lf 1499315) (lf 1499315)) (node (lf 104576584816600607743361050) (lf 7674728331454972461094) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 12013756563) (lf 981890282352754752) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 666609718919331852) (lf 4362575931) (lf 4362575931)) (lf 107598678076771388835266596) (lf 3440955)) (node (node (lf 6375858207) (lf 1080969471201902632) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 855785093397463048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1062978719843958954) (lf 3408231)) (node (node (lf 58827831877675) (lf 8412553067204515938358) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771784) (lf 828753600967917590) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1728691) (lf 1053968763756265483))) (node (node (node (lf 7231862348606289805445) (lf 94568469332008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11946721428) (lf 8855464081656258527296) (lf 11946721428) (lf 11946721428)) (node (lf 794717) (lf 936857586492899398) (lf 794717) (lf 794717)) (lf 3162391)) (node (node (lf 47830836371475) (lf 1008923974744932438) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565935583414) (lf 101166210834470) (lf 105565935583414) (lf 105565935583414)) (lf 16040911075) (lf 3293509)) (node (node (lf 2885984291) (lf 1026943867054456872) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154308) (lf 6493920523659648335884) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16175177957) (lf 3457393)) (node (node (lf 26941055131661) (lf 8265105215404137693238) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810643) (lf 7674737329858134196246) (lf 1810643) (lf 1810643)) (lf 2023639) (lf 136349911810072))) (node (node (node (lf 352267) (lf 900814493943660588) (lf 352267) (lf 352267)) (node (lf 135802102669479) (lf 8412724213885960978504) (lf 135802102669479) (lf 135802102669479)) (lf 123160269373654) (lf 3244321)) (node (node (lf 1261021641035644936) (lf 1035953269090599012) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1597507) (lf 828743704423596040) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694) (lf 3178833)) (node (node (lf 55528357437477) (lf 8633913990591875072044) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107553867) (lf 7674521151578461880332) (lf 6107553867) (lf 6107553867)) (lf 16175194343) (lf 3539321)) (node (node (lf 1062944631225090188) (lf 9150666024534118629430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967038163) (lf 936849888300892192) (lf 14967038163) (lf 14967038163)) (lf 1007709) (lf 963864884028997656)))) (node (node (node (node (lf 286739) (lf 1008911876090232856) (lf 286739) (lf 286739)) (node (lf 62126769446953) (lf 8855419042361449857082) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711868617) (lf 7305703377987562766374) (lf 16711868617) (lf 16711868617)) (lf 3318163)) (node (node (lf 1712305) (lf 864793393506025530) (lf 1712305) (lf 1712305)) (node (lf 94905178124558541550665770) (lf 9150612001129799385178) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15772459235) (lf 3178801)) (node (node (lf 990879889489084564) (lf 1116992771199516712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490495683) (lf 7305631303900850290696) (lf 13490495683) (lf 13490495683)) (lf 109412288176133265261609002) (lf 3408225)) (node (node (lf 12215181474) (lf 8855446056262632734764) (lf 12215181474) (lf 12215181474)) (node (lf 5302214727) (lf 7674755343157132083220) (lf 5302214727) (lf 5302214727)) (lf 1007735) (lf 1035930175722176523))) (node (node (node (lf 1409392645) (lf 1080983764853276696) (lf 1409392645) (lf 1409392645)) (node (lf 12550856883) (lf 8486403099391829803072) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 909828291207708714) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 1243006692703223812) (lf 1053947876390813760) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738356244535) (lf 936831194120192022) (lf 35738356244535) (lf 35738356244535)) (lf 15369789605) (lf 3244351)) (node (node (lf 53330676293657) (lf 1008916274136809512) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 1071957875511640072) (lf 127007083520195) (lf 127007083520195)) (lf 7315742821) (lf 3359083)) (node (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 131956429430984) (lf 6494019608349008805910) (lf 131956429430984) (lf 131956429430984)) (lf 2023543) (lf 94568469331992))) (node (node (node (lf 581639) (lf 109961632350248) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 9150666030031676768320) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 7674737355146901635140) (lf 1843421) (lf 1843421)) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 1117010365802020950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702560) (lf 114361558278224) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040911047) (lf 3227975)) (node (node (lf 11208532131) (lf 1080992560946429992) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 7305577262904345001996) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 3359091)) (node (node (lf 26941055082509) (lf 9150548930943806783542) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832787605) (lf 828752502127362080) (lf 14832787605) (lf 14832787605)) (lf 16577650871) (lf 105557411561496))) (node (node (node (lf 11611119757) (lf 1026915283510263852) (lf 11611119757) (lf 11611119757)) (node (lf 135802505322663) (lf 8634103157169387765832) (lf 135802505322663) (lf 135802505322663)) (lf 1585320401457348688) (lf 3162407)) (node (node (lf 10404224882845061103626) (lf 1117019161895043174) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5570617411) (lf 8781316786604770230280) (lf 5570617411) (lf 5570617411)) (lf 16712081639) (lf 3359063)) (node (node (lf 15369281699) (lf 8265006130714777223212) (lf 15369281699) (lf 15369281699)) (node (lf 14631395522) (lf 7453250294686092181516) (lf 14631395522) (lf 14631395522)) (lf 62129856716849) (lf 3391869)) (node (node (lf 4228259887) (lf 8412580091001303466042) (lf 4228259887) (lf 4228259887)) (node (lf 14967038103) (lf 7231871364596804927524) (lf 14967038103) (lf 14967038103)) (lf 761917) (lf 1080958476085461016)))) (node (node (node (node (lf 1204357) (lf 1008916274136809496) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 8855446063959214129210) (lf 12953460909) (lf 12953460909)) (node (lf 16711950537) (lf 882806693175001126) (lf 16711950537) (lf 16711950537)) (lf 3482023)) (node (node (lf 1812127763) (lf 1008908581582143546) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 9150621011627589025888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15504007363) (lf 3309873)) (node (node (lf 2214846487) (lf 981886979388424232) (lf 2214846487) (lf 2214846487)) (node (lf 13490495621) (lf 828752500516749320) (lf 13490495621) (lf 13490495621)) (lf 131407546245291) (lf 3539297)) (node (node (lf 126456052375714) (lf 9150611975841031946284) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 6125057705276382412822) (lf 7449731143) (lf 7449731143)) (lf 1007699) (lf 981894675969933319))) (node (node (node (lf 11074084997) (lf 1053965465221333016) (lf 11074084997) (lf 11074084997)) (node (lf 12550824083) (lf 8265105220901695832128) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 891813893100847152) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 1286293) (lf 981894680399265864) (lf 1286293) (lf 1286293)) (node (lf 34638576148527) (lf 891800695404544032) (lf 34638576148527) (lf 34638576148527)) (lf 15369543845) (lf 3375425)) (node (node (lf 10625756967207516225560) (lf 1117002666804314152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1035945575462789314) (lf 7453376393276635529224) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 925805) (lf 3506539)) (node (node (lf 102266125508770) (lf 8043681236124437119030) (lf 102266125508770) (lf 102266125508770)) (node (lf 1794259) (lf 855785094336987158) (lf 1794259) (lf 1794259)) (lf 7986798679) (lf 109961632350232))) (node (node (node (lf 40134926082057) (lf 125354795368488) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503578646) (lf 8486466154184659615816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690034775) (lf 3522841)) (node (node (lf 117659959222418) (lf 1053962170041974874) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115691389089) (lf 5460866824533992112136) (lf 106115691389089) (lf 106115691389089)) (lf 15503777959) (lf 3457353)) (node (node (lf 11476983971) (lf 7896026213243641315372) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 8781316788803793485836) (lf 13490512009) (lf 13490512009)) (lf 62129856897103) (lf 3539315)) (node (node (lf 90673421238057828838834188) (lf 8855446061760190873654) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613973) (lf 828753601639006240) (lf 1613973) (lf 1613973)) (lf 206716307161204) (lf 125351036780568))) (node (node (node (lf 647199) (lf 1116987276057837612) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 8855491107652069310536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401323032608) (lf 3326247)) (node (node (lf 102814874558611) (lf 819749693805658152) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 6493929528659879837704) (lf 14161584323) (lf 14161584323)) (lf 16175112393) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 8043681230626878980140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432453) (lf 936849886958714892) (lf 5436432453) (lf 5436432453)) (lf 1657386792527724592) (lf 3506557)) (node (node (lf 7449468971) (lf 8265042167208377647162) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 828759099465662500) (lf 122609976631495) (lf 122609976631495)) (lf 16577847519) (lf 1116992771199516696)))) (node (node (node (node (lf 1597587) (lf 1080973869248479256) (lf 1597587) (lf 1597587)) (node (lf 131954281685164) (lf 9150620990736868098106) (lf 131954281685164) (lf 131954281685164)) (node (lf 51133398212635) (lf 999900283486847014) (lf 51133398212635) (lf 51133398212635)) (lf 3178761)) (node (node (lf 14161191059) (lf 1080966175620202554) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 9150639028225121796196) (lf 102816351084699) (lf 102816351084699)) (lf 8634112179769926238370) (lf 3424567)) (node (node (lf 4228112411) (lf 1080966172666970152) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 7231871349203642138632) (lf 1630279) (lf 1630279)) (lf 129207851638955) (lf 3457381)) (node (node (lf 26940786647049) (lf 9150638997438796218412) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 7231862349700968775702) (lf 6510223433) (lf 6510223433)) (lf 2023635) (lf 1035947767908483083))) (node (node (node (lf 13221601413) (lf 1053968763756265496) (lf 13221601413) (lf 13221601413)) (node (lf 12416491669) (lf 8412724209487914467392) (lf 12416491669) (lf 12416491669)) (node (lf 990912328639266970) (lf 891820490707484740) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178773)) (node (node (lf 47830433718291) (lf 1053952274437324872) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691405495) (lf 101166076616740) (lf 106115691405495) (lf 106115691405495)) (lf 61029808136231) (lf 3522881)) (node (node (lf 15101075617) (lf 1117010363385823272) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 5903624713299868942348) (lf 44535120453701) (lf 44535120453701)) (lf 892973) (lf 3342703)) (node (node (lf 128655344099490) (lf 8633977046484216512566) (lf 128655344099490) (lf 128655344099490)) (node (lf 14430134467) (lf 1071957876451164182) (lf 14430134467) (lf 14430134467)) (lf 16712130791) (lf 125354795368472))) (node (node (node (lf 9740205152083657170950) (lf 136349911810088) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101717107957911) (lf 8486484168583169130568) (lf 101717107957911) (lf 101717107957911)) (lf 12913148743045081579550) (lf 3277083)) (node (node (lf 13745439023113) (lf 1035951070067343456) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624272048) (lf 7453115184498247565320) (lf 106115624272048) (lf 106115624272048)) (lf 135805726941383) (lf 3391821)) (node (node (lf 15235113123) (lf 7084387488397454164012) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 6493929530858903093260) (lf 13490495625) (lf 13490495625)) (lf 13503521126143398363182) (lf 3424633)) (node (node (lf 130304007577765) (lf 9150611981338590085174) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834326425623) (lf 828759099197227040) (lf 47834326425623) (lf 47834326425623)) (lf 1007723) (lf 136347495235608))) (node (node (node (lf 1319053) (lf 963870386285101110) (lf 1319053) (lf 1319053)) (node (lf 12953526455) (lf 8855419057754612645974) (lf 12953526455) (lf 12953526455)) (lf 15101304993) (lf 3162411)) (node (node (lf 102265051635858) (lf 1116987273641295912) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235342531) (lf 7453160220494521352200) (lf 15235342531) (lf 15235342531)) (lf 136355549855972) (lf 3490139)) (node (node (lf 30239724216359) (lf 8633977040986658373676) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529797) (lf 7305586274501646270484) (lf 7315529797) (lf 7315529797)) (lf 16175194289) (lf 128649974185991)) (node (node (lf 1450033) (lf 8855337977568157040698) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 7453277329477995986980) (lf 122609976533143) (lf 122609976533143)) (lf 16510730462) (lf 981886979388424216))))))
set_option maxRecDepth 524288 in
private def p26665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e024805e8a23177c28845138bbe144a287c5df0a1d14362ef850c8853178421444238bc2108a253c5ad094d03be03280ee830b01340c241ab80ce06aa078c06501e103d603280f48653013c1944327809e0c9a036c06300d90c960278324865b013c196432b809e0caa079c06501e5062e026818a830f01340c340cf8096033a065c04b0195033602580cc8193012c06441ad80ce06b21b5c06906d5109e2f08426852f178c14b42958bc60a52149c5e305250a462f18290895316b425444a38b5a128a252c5ad09491cd63b087528e531d8439446f38ec21bca34fc7610d3d194e3b086528e3b1d8438e47158ee21db236fc7710dbd1a263b886888c871d6432146c18ed23422304c7690c111afe36086be8d1b1b0434646578d82195a389c7150e251bd638a86f48dc71c5437146d98e2a1b62397c7490e691cae3a4872a8dc31d2437046d78e921b5a38fc7490e3d18463bd86108e4b1dec397470b8ef61c9235ac6b50e7d1c2635a870a8ddb1ad437646c98d6a1b22112c70904491cee384873c8e0f1cec38346698e7619a2306c76b0c191b163b586c48cdb1dac33645f18ef217c23b7c7770be11db63b785f08eaf1db42f847558eea17c23a7c7730be1166e3ab859a8d331d542cd46118e9e166a112c6990449005630880148c1b183400a46098c12005267fc04919fd34a62b28d27858206fa65ec04d1979334e04b804b19a510962f084249a4b0bec1994cff99fe0162691c49b00451a2e3a4868a9a4307bc165821099f7047c026824f19f5347e2b286048d631c2435846dd8d6a1b7232cc7690cb100c603181cf006201b2340c14f02ed18e634081ac80f718e403d46458e76191268ec2cb0261346e365861e9a330124034860f1a19345e1a884d7067106260c4807a997b07cc65e46db8ed61b6a319c04900f618cc3b4861f00ba001465f4ce180f633840654d11823e01946884d158596228a689c24f0c99344604b824f19bd34361c3804905da3432687c0491a1b0d0c193463780f618dc311805c8c7b18f403d4d0b809203840654c7588d631d2684c63300f532fe65f81869a0f02dc1ed47518ee21d442cd4d058092066c015805899c7188c3494cc581c206740f6864c8ceb0b2c10a466f88d60e9a326c0490c9a1c2433a8185001e0014662464d8092189c3268ce2831319bc0c44cc980f6332409b4ccd802a01ec666860c8d0f1c243434d0387de035236ac6b50da918d631a807a9a030a34667c07b199e03ba63ac07b074e31d43194cff99d604c266bc14f19ad33f6024806d00b6188c3174cfb812e0322212c4430766115c21241a980ce06a2653c2ab04120b4a33dcca70cf51a963b886a499f31a8c35d45d58baa33de2f8875d0ee21dba33ec7490cf933d664b84708df31dc437c475f841e0b32351c7610ebd18ee31d807a8c3b0b3430e86a299e701fc1724cf184c6034a677c1ab0d0301ec66686808cff1da433f4ced806e322a338c7590ce133ae33386238eb2188a672c0e10261337e025807b19c2033a348c6810d22084a316c76b0c591a3e347821299b71dac340466f99be19c2309c04d19c9183e36a807b0c2618f2305c66f0cea182c307861f0da6336a674c63700f5336e66d805c99cf01ec19386370d9f1d643674ce58292061a50ec1a71439338e02c800301911a463b5869099bb337403d46498eb21922670c64919bf1d6431b4cdd8c72320c06446978c1e1a5a66dc007064d191e3b4864699b3012c01580e1196f016403d8cb70c3d335e130818e8cbf1cec32f4cd584c20902332c6650cdd334e08e80c899a31da4337465b8ed6196a365c7690d95333e32d8ccd8ed618d2665c13100f6332665b8662998f0264069464b8c961cec3394cc581920164661c6470ccb1da430f4641826202bc332876b0c81330630786748e631dc43984cbf8cea01ec307863a997b05240c24cbb8142041265cc2110d1f01ec3478cb78ed218ca65ac14f031d1d1e0a781908c2f185c3a346a18ace180230dc61b0d4132ce0ac815b0b5132c62d885d29943328435146158ebe185435d82cc995f089c1214ca98be211cc654876e8d6f31dc011461d8c3a1ada656c2cf04ae32ae35b869b8ef61a6a654c7710e1d329e30a86ba994b031412b47538ea6166a651c5bd0c011bfe05385a88cab023417246198c321952355c6ff0e2a1aaa37bc77b0ded32863bd875a8ddf1dec3774c9f803a007c24f4c9d82be06e264dc5bb018a0f9264cc5d308de325e3af87610e2132560a981510549324e1528c9182a206e2647c2c1054532361ff83f70155322e1b1806099130bec1b74c8785f60dd2356c7690d59321619a85cb0665320e39d864a99030cd463fc4c909a616a263ec229048131ee2d684a918f317c438e87610ee531de0a981550b511c063b4870098eb1da43734c738b7a171427e4c7186960bcc19a4c6f877e0f042d38c6d04811ae62f882cd0ede1dc435c4c6d82ea05bc0114c6b82ae06da634c5ab0baa1294633c75d0e371dc438d4c658bc211141b484268baf16ac2d985d698c702a408045d98b561762630c5ab0b6a175a62fc8b1054e227a62ec8b1055621d262dc3b90776008a4a7c533129d316629c820d0aed0a3e2f18223055e0a9c1474c5782ae065a62ac4430bc2115c1d9842298a70e7c62945d38b56174a629c321068d) (q (ReplayFast.packedGroup 6 0x17fc26c83349b6f0b5c1258229058d36d627181968edf1c4c3b74db3814e0a6c23281049b63029c0824ce1809633826d7c045004536b624b8dab8b9a16a26d4c4bb0a9601c26d3c1eb028e070c0d54da58ade08526d1c3f31b43028406d4d9f87da0ce26cdc29d058d366614e81b69b0f121c2524c97889e17d2632c3bd08752dbe04d80fe8f530a0413b47a7850a0b923d2c5410be91e8617d83348f3f1c74399479b8eaa185c2bb47938b4a12ea3c7c44308e11e362978d988f170edc1ed478982e6091a3c0c229048d1ce62e784048dcb089c12246e183660a9236fc48f0a411a9e226868b81f610ea2c8cc970ba514462498491004510a61db8438870b16442e94297889217d20ebc6e50bea0e142f681d70dfa1cbc37d86a3052e1e946cc87a70f36366a14bc3850bda10a40eb86fd0e5e1bec35186e10f4201a403385430a961e9c3c58513055616443c986df052d0e1637283850f52075c37e872f0d161e9c2968d990f4a17d42a585110f1510a637087a1089e075c37e872f070a1ea42a784290f4e1a2c2fa8d9b0a2e15142d085f905421e2c154878e8d170e143d485370bea14442a2878a8a23075c37e868b00c6019c0ea820b0f1110a603480670a5a14421c2c6e503ae1e3437e41d78dc21e840328429070a075c1d8859f0bfe15943d386a718ca1e7a353c3850dc21e8421481d70b3e17fc2b2844f00d2018c03383c30d4e0dc421e46a7878a167c30184370af603fc1d6829d090601fc5b7457b82760eb424141d783ae1e02213ccf9059d075e1c286e10f4210a421381d70bfe113c09d84830af617d2213c3850dc21e84214844f0bde17d421385490f3e1e2c21d82a90f1e03ec3c041d78b420e1437087a1089e1e0403180670bea14ac2a486a70f161ce434681d702c61e7605b82468f1b1cbc2fa86a78a56361a1c2c6e10f4210a4227806500ce0e142f784450f3e1e041db843b01f61e3c3c683850dc21e8422784291b4211143cf83b708721a9c351879b1b3d10a6032806908aa1184231879f0f3a0ecc2144da18f4e17ac2f786e10f42019403384450f3e1e0423083b7087603ec3c78da10f1b0a4c14a82ad0446180c2e4878c9b4301a403386a70d521a8c39785110a26153c2c886df0bfd0e1637087a1089e109c1c2879e9b3f367c2ff47ab8a8617d23cdc5af0dbf16f42e987aa870b1b843d087a91b4216bc2de87ab0ba61d7436f853700d2018c1c283a108221e6a6d0c6e10f4211841db84390bfe15ac6cfc5150be9109e37087a100ca01a421383b3080e1e726cec21905c5365e0d985229b2311042fa46e18dc21b942fa4d8d84520a82372c4530f011b8e10c85888dc314ac22386e10f52361c2a385410a921c943d287a70b5a177c3ab878b05520aac3c787930f0208a416080b70542324412346e1888e14ac6c686e30dc201a40318d908dc314ac03480670dc21b943d2854b0a861e2c3d385df0a22144c2a7858d0c021d5415482ab0f1e0b043c946e58dca1a34295806300ce36643d385450f16365c6cdc5450f160aa4155878f0f2608a416086010a2e0a826ccc06900ce3612371c4470a5601a403187370dc636426cbc1d702ce1e226c6c4471b1936562e98d938d461cca6c6cd8d0a5616f43d585af00d2018c2e9875d0dbe1cc46c387a91b230e8c1c24d8f8bf60a8a6c6c5c70f3a16f43d585af00ca36243cf8d8b884a1aae35586fa9b13112c2fa46ab8d46174a14bc06500d2019c2ff860108aa118423182ad05860b043cf879d0f1a1e3c1d98223052e1aac2144d8780d2019c2a385410f4a1e9c6c2c4890a25360e02686d30d9e3304674800b030d360603483930d8134c61798d309aff0c9c68d805c9afb0fdc6b784330276119a6bdc4950a4135e622881129aef00b41a083271aeb346c02d4d73877a10e26b8c0a101fd35be2198c629adb171c3004cff8596046467f4d6b8246093c0644d69896e359e1ad831c9acb05dc11582429a6f150c69b4d6381fe040c054843884f70d8413d4d61893a348a6afc4d909be16a26aec49f0b51356e22985f49ab30bfc17e85a89aaf1b541924d5580ce07d4680463980ce07d414686389aa719940c34d51869e0cca6a7c1451a0a353633281849a97089c1204d49869a0cd26a3c38b0d81351665582cc9a870b5413182c69a8315042b285249a7f106c07a40ef851a047c0774d3d85d20c9269dc0d5003e0cca69cc27104da16a269bc48f0a4d34d667581328e1b1bdc386846e9a670d7c0304d31869a0cca2c0c5810be900ee01d80709a5f008418e4d2b8d8218f430f86d51a5534b663b81769a57017468cc007064934461f080ce9a1f0fbc06c4d0b85e60cea684c1c7004e01b267ec2e5058d1bd637a80d299b30ba41934cd38b8e17fa662c6bf0be1330e017806c8d2307ac34881aa8deb028c12146998dea1a6265fc097022a18bc31586310c92196433480c901de04c4125877b85120b2416347798be21afc16742f785f20bdc2d4477782421b023bac0591986334a3b9c5dd050d1dc62e384630bfd1db63b7871308dd09ee2ee850484e709cc2d0827a8ed7013465f4189809a06223b4c38f1a31182e027860a8ec3045c66c466f871619ba33ac1ef0ce91d660fc8d108ea7018c67e4749822e342a39fc11719891cf61c48d0e80bb012402e40598092016202dc04900b5) (ReplayFast.packedGroup 6 0x3d460c784e69e9f1c7435d4f4d82ce31a27a5c2c11dd93d2659c8b4284eb170c14182749e8f1c2c3ad4f45890e16c46344f43825e1dba7a0c5cd04f13cfe35f8ca69e7b16f42ff4f3b807a01c2721c3011c853ce611782bf05453cde29d853f13253cd62a782ad0c093cce1e280fd08753cc62d08c8e9e5f0b142e486029e5b0bec1b84eed9dda180a795c5df091214bc794cc79094938c62ef84890a5e38c2793c5c70b513c962df84e69e47172c2734f2188ae382a78fc59108e13c7629a8e069e370efc0114d858a5e361278cc2c51e313a2e2ef848b0b623a2a78cc5c90c0d3c5e2e2848d09cd3c562e284e69e2706fc01083749b2b16c46ca8e189e2302840804f0385823c0a787c3a50edd3c3601182371e170f042d44cf999f2174a784ca171b96284a260c32109811cd639a87330a253c1e27384f30665109e2138c608f3f1e7c2524aa18a5a2a82782c157037d3c0e30286030b8a35fa780c5bd0c053bfe5518535153d37fe0f58dfe9b730fc46dc4d69808a35a26aac11f1aa918e608f86389dfb018c7274ebb8a8a3aea74dc04d1d3539260908e4882d700ac0b54dd9872e37623a9c0270ea53b960ac8ee49da701147694efb8142396a70cc52d1c311a2e226868a9df3028406946df8a861b7a75cc4cb1d71327628d8c9c9def0dcc1b883b705ea0f6a77ac4bf0c153bce0dc802106e13bc61f68d309ddf0e8c2374eed8b420a82775c1ff05c5388e09e8e229dd30b0c7284ee782ce14f46c34ee584ba064a771c14f03253b86360800d06493b7e2bb8dbb0bb13b7611482a29a43070c6904d7f8a3a15aa305cd7f0c1538fe0a48e3e9db711946324ed98a6e14c429d8a9c9daf0a940ec8c929c9b02a47264ed5828a07e40c24ed383b23b4625b8ecf82a205da766c3b708753b2e2d482f71d9312640114ec785e60cca762c4cf06693b0e28e83709d3b055c0dc4bf197e2067474e4ec1814233c275fc4511d193af601480589d7706cc0f14eb98b3a168c75bccb303213ad6030801b06653ace29d84a29caf12fc72b4b39828a2ce23b7c76f08ed3ac621a81009d5f045c6704ead8496366a5b6c06300d22db2755c4130a0d3aa609283e101953a9e0e7806c9d4b0b5c3c082c69d47092c3b94ea1841a0aac1694e9f8a92356a74ec19b17f92c4e3b185d2961b2c34589833f161d3a6e03181ed0c792c0619f8b0088fb11f42fa4e99849e1cfa74bc7630bb13a560d3828e9d2706740f686c119c2187c00180589d2305243b5461383e6184a6a7c19b1a9d3a3e33881869673066472f4b3386f22cca570cb3906f62b82746c5490be9053621a8e52829705340a586109d17174c744c6110eb53a1e36886cf190633a400480ca9d0b122429784a49d07141c282848d0975344e0fc8d129d030d046214e2f8bb212242978e2e9cff191c0644e7d896617d2683c4531a0d375e08e8dd69cf715041b84e7987a617d273bcc3f165539d60628181174d35fe00980051afd39ce10c82e49ce32bac19f8ae89cdf069c5d84ccd818a2be205ec0c1017a333261fc343068a30fa736c38116d535de2a585f48307341430f81830d81303e1748d7697e32fc40cf8c0e9cd7338c1094b8181ba2be25bdcb8101c2038c5bd4b819702037c5ca464b8316192c0674e6987aa17d2733c44d0be939960ce819b17ed398e2a581730f260902730c6250da20d0c192800700b5397e0f6876a8c17182c0c34cad823a047c6564cab99560b3a72ec1bf045e0a8a72dc3f301a939660a28e5783f6061a699c0391a65395626b87469ca70bd41b74e518b921802727c1f119d1393621981049c9732cc0c74e49884203d2723c04b024a18ea722c3bf1c870c0c2d44e41886a322271fc1f3031538f605283fb01b538ee09180ce9bff013c25f80690a1605243b58cef041637fc2ad4e39825e38de21385d89c6b1464719c30306e138c63aa872f0a191bf639786fc9c5f1d7438d84a29c5b159c715c5c50bfd38a61da8e278b9e16a270ec53b1c3900d601a80609c4b12242514e2388a2120a710c5c90586180a70fc3bd08721e842024e1d8616128a70dc22d0166091a70cc55109161432188c3110632008a70bcb1d182e0d0460c4e15882a1402709c71d0e89354e6a9805c9c230ddc60b46a18b8a1a826fcc5311bf12d9e207850096c738445b3837716c538461bc837b1789383e1d1876c9c1b169c1214e0b8ede11c2704c5470be9381e38a875d0bb1381624a85690a51380e2a786009c030e4c2af8dff8e7618ea6fec5b50bab16ac2ea4dfb86d2108a652c5bb194937e624481a706d2144a6fbc4c70b5137d63aa86170ae137ce2a285f48d531cbc3544df18e5e143a6f7c489094937ae2da8dea9bdb1a9434e4deb84ae174c6f4c61b0ecd18260a486089bcf185c3aa4de58aca16226f1c71b0e2a1654252460f8c1e0c926f0c1570321377e0ae815f0b5137762d4815f0549376e37c870f08e135261798d489bb312fc1954dd7812e33826eac06907221b020b5c19b028a05aa6e9c29d01fd37460ec8dcf82a206da6e6cc5b1b59372e29a8d869b9312246344dc78952371663385d29b870aac167468b877a1a2a6e0c37906ee2d3267bc5ab18c20aac67b4dbf8556083435c4dbd8ae636ee30b87629aeb35d4192459386de14a212dc08d00fe2d4a129c2530b26096a6dcc3ed05fe))) (q (ReplayFast.packedGroup 6 0x3ace05b8cae9c67168c719843e9c270e8418585711c263aca7e1c2271f85414e13f8cae8e5f09fc6a544a589121c7c3979053094941ce022855ca00f119480347558b5a1d52838c53b153d41be1fe83f71bbd18de0248636a0db32cc0c9506b89ae3522834c6b3036d419e1c782ed064941960dd81b702be1482688c1251a21418e2478522a0c315942914ecd88963b3282fc71308aa11c26c7c4951b2d1a9e2d0859f01f6363c353505d888e1c527e3c44d1f8d3bbe2238eeea0b7088c12a4ceb826233ac02d505987c235d282bc223055e095282ac52f0e361cc46c390538a1e058c0d281e2a0a316a41e582469b2f15146cb504f89c60642753c02f1d4d39861c48e609b4b07c46d2502f81ba40ba818c54120613ffe2978ffea0031134800450f8a5e143a712c52f1c492f162268bc49b9b00846e64183809a060a05ec04b017938060348e0099bb012c66e4cad822a32b2743c04b1d0d40be08b902ea09b0d14825c02d00b54126339862500b200140c34d7581c239841a18c830e9200440018d749baf01946eb4f538b5a3d4a6f1c5ad1bc5411e222874e890711242414fad9f5a174a822c08f05c9410e1168242a083058c254503f81160b7a81ec13f05c5120e2308482954714c429b8aa2a07700e40304c6b8a4631ac273503984623c2a81bc5a50b3a09da81ac65b0c41138627085a8a02f04f46bc4fa78636405a7a1c3b7077604121dfc3bf060936b62e78fa6970305d47a14b7b844e36b20e9c1a703a52b9e5bd8b0b17022b9a765c3b51d953e062218f80a0670c4c1dc83daa063158c2914e278462389a5e2c0f91789389e1de8e268d6708a4121455d85ea008a15cc2b90aba1ad4359502f812a032a816c21903d140ae180836ea053035413c4fb9a0463c2c7dc4f9385563e4a813cb17126d40961f08dd6a047089c7135021889a0f1407c8371087d3d0e63690191e85402e2e682310b513d0e05882429ccb111c7a14b17a0162c5c7328beca03f09e480ec0a50b513c2e2e78f0aa03308ac1168022a02f0c4c80b42318462406280dc25f0b5140461f585a89d1716ac7455007877a401a805d0112015406611980229d2701347495017816e404a80ac249048e089c14350139c36091c1158022a023067c0cc8b1ca01f0abc1538426a01b02dc124500b981639945925009813a027c2d45007889a10e231cc1490c712b36566879a978b0f1421d4bc18a6e175257dcbc515f60d0c5e05005944e26c4062880ca007122470e500181f610fa7ffc4890a193ff616082a09ff70a1c1204ff98b5a3c72231c4631c593fde23086a6898315442604ff588a217d27f9c28505c115ee228857a9ed308a47b44ff1843a0b927f7c5cb1fdb16a4764c4971d913fae07d82a29fd316d47a64fe788aa18127f2c1631f2d3f8e1da83db08123f86022831d004205da765c5cb1d953d36244852f1e993e5e6f784a49f1b11547cb4f69816e091c7c68f689f7b14bc6e449c58b6616d44e24f699ed202dc1218fc5050d3e367de82c102a20a827c3c0451a593da67b48f8d076a0fbc7c34fdf877e125c7af4f2b841a185274bc16318cd37be38f8e96838b14f42d681c50e2a1d5c79587430e4a15cc0e1850e83930e8c2bb41c5838a1d0c38d87311bde07242874c6798ce176267fc19d19fd319e6338dee9fbb0a1c63e4fc385023f0a7edc05703453f6603d870708b13f5e2338f009fab1b643904fd38bda059c6f78e1303893f4638e87109f9f121c3a84ddb8886376c62a479f80821a020e6c3a30edd07162448573038a07343cf850e9327264c29685330a5e2652287c4890a1d37766ee8f669f9b177c63c8e249be33efc16647558eaa12246f84fcb891616e42a88fc98302130a37ec6fd0a193f1e07d8f889f8b08a42ee8fc3816e090a79bc2f706391bee2988f36884b0ecc22b86fb08493f062d68f2a9c0f16ac7034fbf8c2e1af26c5c5b31b153ef616081b91b193eee1d08fa29f730efc6364fb7841e3b7a7dacd6d1f67119c3024fb18b8a18027d7c3bf1e4d3eb66dd85769e7f0aac0978f3f0be13eae10585729f53058c0d14fa7877e16a27d2c3a31f47082c76f4fa1850232ba7cfc7130e953e761d9845719353d0e1cf8f429f3708342b947418e161d027ccc20d041624927cbc54f0bfd3e562e38f849b5712346d5468b88ca1a2a7c9c20905991c36221842508ae1c327c8c48b0aa2143a7c7c3b51e4d3e367bb80f701aa3da211bc235046e008a798cf311f093e2e16082e09f13043c03f8110938f16cc2da89c69ed308bc16285c91ed209f27c3c22f1e320b142e48c9d854232742d44f858582180a707c4471c1d3e0e11a84930b513e0622b870d18a92676298899c9eff0e8c1cf8a629ee33dc4299852d13413df6298853f133d3dee299852d12b53de609c82e29eef08bc16282a29eeb08bc16282a09ee7153c2b94f71954614e44cf4f4b8b8a3b2a4cec5370a7e267237dc6fb1e071bcc64d4a9d9e063d2a4c9ca9d0a7214d44c94a9d953a14f44ce4f6f81a6101246bc44311ad3db624c85a89ed7239422188da9ed33a741504f6783720a927b2c39f08dd3d8e22188529ec3111c46f4f5f8b9616a27aec44711c93d6e22388dc9eb3111c4544f5788960edc022804107b53d5610486b88dc7152437146158c2a174a6e2c52f1b8a38927a9c53d0e29) (q (ReplayFast.packedGroup 6 0x42228b3c06701c2045c0f9819b0ec2344c1c5838d1696441c5aa516581c2458e0698b3a8ef707ac0e18ce30ef606a28b0c3ff16a931d61c58c74a2bf0d445a94f139692335c5a046ff853a39348af8b511a4a10d478983fd020a147c37f515f9de237028aec509037d456e0078186a2b30d5c26b8334a2af15b410f5155823207bc36041f580ce07d4674515383da45460478b46a29f096c8a6c389070e0e345a78b5116ae133c844514b833645265a482651685451e17b8daea28b2d241328b3aa287045c08a8b3b167a45060508d02a27f15bc8834f499b3e12f426b8f48a27b34cc6e0513b83d607b40f88b45168642a45ab5139867e2d3401c833d00c144de0e18b44a26b021412d8ad72266067c015805ca2670d0c0428ad6a26314746bf837106e600842178e8d037144be0e18199042544b61328b48a25732d45a0512984c22d22748c0671d21449e1259125968a448e6cd8b3ca24306640ce8b4115ae447e88a911da232446e6768ad6a23307ec0ce83431de9445e1c4911581122d4a889c435190d44460f6804d0ed618ec347814302921cec0e08b450ab636640db850905323d9a887c55b0a120dc26a9c0010016354a71ec0db1c7a028c6af510d9bc22d12885c19f168144261f78b54a20f17f45ab5105897e0ba41cb832c9bef13346fb434d869a3b12881c06f022543f62ef90fca2030fc41f485a896bf0fdc1fe8cb296b32d640e581c316bd2d665ac81c7173543fe20185a8a1fb17842f18a0c971b37045c64b8fa1f62e3c1bd8b52a1f70e041bb8b50a1f30384066504fa09e138c010833aa1ef139c28150f599c23a1c879c011064943c63d68855025e2132877c0a701fd43b61538890a1d70aac4334f5f876a3d7a0e6c44703991dbe2ef876e99430e8c23b428f98c232841474e318a8e325a37ec4430ba9108e1b485310dfa108a6dfc5ad1c612f8629c8dbe976f2f840708bb69edb17147b650e98bba2e52873c8950886225a872c447112d438e0d98ebb03cf02040f348d791ae2382669c46519a5438663e86b30082434a86fc3a3107543760bc84c29b8f14d46e3472d8c361cb27bcc2171ef1436e361830ca1b305448394fcd8a5e3f3286bc69b0ead43562a284950a45434e0d981b502ed3f262dc8fc8a1a30a14867c2c1219d327614f8d6f1939433e81f8f8aa19b0abc865c5e3054e1ae2864c3d5048541be180843106e93eee13c901f1c52035218fc31f1ab61ef2717c2c105bd36460b18c7c83a70aa40e9482b84da034a1a3c5a909ce32cc717431f868e20ac18f83bb07720edc1da85a70b46171482886d90ad21534411c16d02e2008a36cc5c50daf119c2ff43478dae0c7c41985c51b220d1c41d86d9061e0c5c80c85a91e9612147f28e1a8db320ac18f8507068f36441a38043008a12a21a3c31f1b221054697882b075e171418e801f05ee20ac41c8415102e0e8418383d70816208c11380d7068e058c254c5dd04910d1e11488010bc6089c3fa85bb04420c7c41986d70b5a12a438c87210db20d1c2ee824902ee151441b84890c220f7c5dd4d2f803234ba717c26b031d36462f983db016e1ef2415c82b063e20cc278830b102d20ae4158495106e0c7c4198e250e3e1d8c27785d9107520ae41584ef107520ae18f88331b22150441b84f11055364618f88330ace36443f584f10faa37bc41b856320c238b42e28e2f211a139c76fc3ed1a4938be35090610ac613c46c885671c5a17141628c6b036e41bc6924def82ce37bc7424d918a9213c440b831f10660c2c27785670dae086c2c4808d010638bc41b856320c206cc0d888010bc63b7c40782a703d2058c6c88c7a9dbf152427885671c5a17147748e73205a3d440b8823f1c820bec6928239191a008a717c83b1057205c1858e2e8daf0c7c29d88328857063c65a83498456090218fc4e91072171427684eb102e1f5441d8fbb0bb21d743b186f90c2e0c7c1d885f50a6e0e8422085710a9e17fc22a842b1056108c1b283691af620da18fc48d0b8a16a411084eb10761f54274883909da17643ad869b0ec6185c36b88170a6e0e8476f8fb70ae2203c2a78ee90c021fd415685b51c96095478b819d063e0d227ddc8170a56152c7dd87eaa07340e401150c78ad23cf2862c3bd2055416e0c0905a980f104418e4c058092012c0278afc95e7047408a8af29807301c602838d1805301e1c48397180d430e2358134a18301240f5807a99c742840cf8ce2a17f16cc22b8c98a17b00bc29f806ca17716b44758c6d048d37ee1d98dfaa063125481850b988a60f6a2b1c5631af53bd61cb8ef4a16f16e40c090568c3b0a3c157861ca14300ac85050b58056016a859c6690d2942c60ce9048a15f025c06550ad812e03c2855c41b08b542a60ab90a789a20642852cddf036d338e6718210a14717442834cc983de3322850c19f00b1427e1a58ec6a13b009c02d509b8b6a16cc4da5099802e425284bc01f002e150c18e429184460a4284ac01f0639424e06e8b48a123237c3e0812f1159423e44188550302237a846c157031d422e05080d4a1130bec19d5087844e09fc0208242a10b0034009876aa107229409787b8a1030bd41b8507f87320e3423750638a86418a83ec04b009a096283dc54903c541e62248461087541de04c80d6a0eb112c76d4e6b9cd601723c7c4570f1d) (ReplayFast.packedGroup 6 0x4545a4807b0c761da46a1865f0e762d4414480f5083615842848374835b007c05080a3014a13945a18df704a2047c5a5804d167a019433080930bf216a42fe8b55024201ec32f81ad231e2d42126c263169106b6090842101e1047e0d680a5014637dc00f81ad023e028459e84e51686013405180a504a20ab4049801d049a40d46aa8b44849b013428485f70b52146c178411f835a028459e80650cc2047c2728b43009a007c05180a504a218f436e824d0cbe0ab4049801d16aa18445a884211c920a345a290350a3614242d4836b05da2d3c201833a8c232cf41b8804d0a121474178c639168909461288b55072a0e445a78b510676463c87f425184a22d3c178838f16a10bc6178856506e109461ff833a849b06b40508b3d023e13945a1804d00ca02940518661003e01ec1288b55049a0e241c38b4f16a20ffc6af9088849b007c05180a5035a028459e811f00ca19842728b43009a01ec1288b550d2a19cc156801d16a6096c0478089167e2d1c56b82cb033a08542b6824d169e0e3c5a882f1097a184c5a2851d20690bc62b582ef8a3209a62fb85a884a30e2c1ca8b4f049b357c8af8334835b2d5c0508b3d023e13945a1804d00ca19845528aa7035a321c31d8ce919821b3c13483dd07e62d3c25f91051bb20cb45a6833d00260bc4177876b03160944126903b1692184456b875b00ae174c2ee884084d3321c00f833b169e2d2406c84e5168612fc02680a1167a0194330811f0c76330415680a50146005c00e824b04d238fc0c581890b522d140a291211cba2d045a3848f21a63742643c0a301420e641cb839316aa2d3c5a88c8d211106b62e28b5701422cf408f82ad09ca2d0c02680a50146198400e85a9092a40d45a28149051a321c0d6850b16a2007c1b84c8780ca1984049868519b6197c31a80f5072e0e4c20d8b4f190e2d4281ac2a3037d1396896903489bb137427285a8a14f0a248ae5059803a0642785c01f003a36d4271851904663c2c19d5035803a063a330c661003a063c330903516ae07f48bc50358cc2007485344e189b61382330c093003e005c00e8b4303f607e40f681f316ae2d2c5a38b450116021c59f8ad720b20a2411b829d167a19840dc8ed704362d042fe856b16aa37dc05283c516760dd40708b511a0a40d47244661968607e45a581fb16ae40745a181f3168a07ec5ab851d16a214240fc8b4b20b20a7459e828903da2d1c0458b3f22a62d4c03c8075012611ac2108e490cc21b74384836b08b20bb46e0919987ba465e6988b4ea0b32d0c0f68b47010e2b5c0fc8b4b01162cfc8a98b5303e62d140fd8b5700f2007c00e81bf036e146c10b82c704663c2c2fe91970ad22d54052833b167641645a751978bf2146c2d451958bfe1674290516d87161154760826319e22cf406c80a307820f741f983f5169e16a41a1916d16a2108483386d123271c1c22f516d99e2007c131916d168e0b548c791919e7a0a1a8c7c51906e145b60f881eb16ae3b0c5a24c75823631d2886c38d21f3023c5a946af967e045c1258b4700a203840488b4904c22d2c8a882cb05761abc26886230e8e45b2854c1230c46012c0fa8b450c3e002436081f9209f42a45a140118246012c070918d2202187c31186cb0c8e43e406483dd001200448c58b57209e2d3c1c4873d03ea12f48865101a09a2d3417b805b067a0d0c5a78eb909ae440419b518d8246012c0008007000600ac0648b410c9e19243a386d5097a1cf45a784e316ae462e1c681fd19d146260ce805ca2d30f7420d84588d1f01340428b3f097a0d8c2ee8d330a0a2d342b6868f067e2d543c38c748d1f1a3c8a1c087168d1a3e25e868f19da2d040cc8b4322d20182347c085167e450c8c4913b03fe15b425e913d16a20e2402781630d1e2d148c58b57097e37845a1518b8af2147483785f71bbe07a40dc468f80ce070c3474e879d0e0c927a4c085167e450c7a4918999da2d028c3c4d7168546162fe8b4a88bb11ac22e5183867e34f28bfc395169e0e641c88b5722fe2d428c0c35122ff0bec762517d854e18728bdcddf037d34fe0df8375051234fa8bcd129169545de1cb8b56a2eb113c1ed5173872e0e641c68393169e2d545a98b51069e3b7a8b8c3e1065545be0068b45065a12f46f0516da1422d025afd08d00ce2d123b0c24b031d031e0ab8b4500ce053c5a08b3b16be0f845aa8143097a45b45ab839722de2d440638b5304b6023c59f8b47033e1d828b7c15702b212640108f6d0862164c83740c785da013c0158d0d0ed21b34063860ca2db13441ee80210676452c5a74b5f82ae2d140a78b4103ef07dc5ab81eb168e13445af515183de45428b5d08d168945a600c8190a2cf048c025824f0c9633a466f8671001e062a325c0090016192a8a5c3e1203b17f45aa4e3d81464072332c08715ae00ac0478b5300f20e1c1c4838b071a2d445a78b5516ae0bec1ff833321120cf471e84e30496452c5a181850cca01725afc08715ae022c59f808f16a6459c5a1916916be06428b4c08715ae023c5a9808b167e459c5a1916b169e45a40c8516b81162cfc0438ad701c2045c0338049011e2d4c1a18d7507c242d45aa861f0c461b040fa81f7220e2d2a8b4c08715ae023c5a9808b167e459c5a1815b82b2056c010910106752d7e1c3838907162d445a78b5516be)))) (q (q (ReplayFast.packedGroup 6 0x2945a783e10cc2024c67080e10669047e00b811f035b322c56b411f809a2cec09280a5169e0f840678b3d0cc2007c00e819d01ea12fc5ab811f0297019c0348b4516a214740df80fd06e9047e0268b3b0cc204945a480a5169e0f840498ce119be0384125824f167e2d2c16b877281eb360c842832c819f033c07a8b57042a2d0c0268b3b023a01940528b4f0cc2024c043808b011e2b5c59f8b5301c20e248128cdd0c722d52067c04d1676047433080650096047c31e8709042a2d0c067824f169603d45ab85fd16aa02945a7804d16760f8408e801f08be106c210836f16a1047e0268b3b042a2d0c067824f169603d45ab80a5169e0e5480e40cf968e08545a180a5169e013459d80cf0712445c12d8ad70e7e2cfa067cb47019e2d2c07a8b57009a2cec08e8065014a2d3c33080932296337a067c0f516ae08545a1804d1676047403280a5169e012c330801d029618d431d8759019e047c36d86b107ba0f845a2828916aa06fc284851d16a20bb41b5841b08ce11ec15d82cb167d052e0528b4f009a2cec1c48b530112096c56b8e99167d03d60528b4f072e08545a184bf009a2cec08e80650096198431d863d19821b541f180f5168e44840d68e5715ae004c002832d018a32da07ac04d167608545a183e31692093c5a580a5169e0e5c08e866100ca012c31e86d50c761cec31a865b029612fc049801f05aa0b1c144856101ea142420d808715ae023c5a983751a1a2d421f1c0a5169e0e5c0268b3b023a1984032804b0c7a1b5431d8cc1042a2d0c25f809319ba06240c5912100262d1c1938057066b021c56b414b814a2d3c1cb8215168612fc02680ed16760474032804b0cc2024c5528aa7049608cc05583b10c7618f466e8cdf0312330436a83e32242062c009814502960c9c33c8fda842b085482c42f188f2119a10ac01d042a44a40c74215809a2cec25e8b4b09a22d5c02580a5169e0e5c08e866100ca18ec39d80cf168a047c14482f11e09047e0268b3b00ca047404986610096333a067c04d1676019408e80930cc2012c68040a58c262b5c19a84bd019e092c0268b3b0cc2007c3398b43049e2d2c5a480a5022e04740608b3f167a0b5c05380a91b36022c5a28b47029206740c38cd10c3e047c02f40a5809a2cec067867316862d241278b4b0c262b5c2018335097a092c0258661003e005c0528b4705aa0b1c2e28237042a066c5a084c9099e16a45ab80a9167a019431d873b0ac2142476b4215803e005c0268b3b019e093c5a58661066a12f4201861315ae092c5a480a5168e0b5416382371d222d146cd8b3d015601941e08633067a0cca052c04d1676033c5a4824f1696184c56b8403066a12f43308093003e067405282d7167e03848248c8301960f74199833d1aa618ca052c335042a136426f8661080612f43098ad7033a3a445a2804d1676033c1278b4b0496007c00b801d058e366c7868b3d0666019405242158cc2100c19a84bd0c262b5c0ce8e91168a013459d80cf049e2d2c1258b570d2a444410a80650592448a34acb57003e15b42b78b5306a235443b883ae842b444410a800b1d1e1a4a339c4d70669184e1ab801700c1100e00b840315ae0d540304403866a033c125804d1676007c00b801d0c26100c070917316922cfc5ab8db509be13645a1824f16960b5c1638f0d229d184e19a84d7099e2d0c5ab819d071a43e45a34403880601dc19a84bd009a2cec3308093003e017c19e833307ba032c6419049230d100e067804d1676184c5a98387071a0e2c5a88b5716aa100c5a18639849e4612309c01f012601dc0268b3b0c3e191c06583dd1aa113961bb8e4116a10cd600f83530669033e2728b53019e022456b40cf8c262d1c272801f06a60ccc1e083dd066a013459d809307da2d5409280cf190618e4070825b167d18e625e804d167619848588b4309ba138c0538b57167a0e646eb4613a1f2139600f835306661394308c3ed16a9139600f8353066a12f419983c107ba013459d8661012604941c58cdf00ca192c59e8b43014e1372201c04d003a0e341c58b5716aa36d47858233222641bc055428d851a01721ffc19d23120a36002818484a300743b041ad897e2ce488f8b40823f0cf464040a5867a18ca026c0a1167a0294051801f0c222d3c026812116aa0ffc201404d809a2cfc12d81ad16ae022c5a3856f071a094408f8b4b09ca2d0c0508b3d00ca184c888404d8c222d3c0d68b57003e01341cc838d16aa2d4c1ff8d50809b028459e81150c260a345a881ad16ae09442728b43009a01943308093003e007403d863b0cbe1cec7488561168a142469f46138c222d3c1468b51097a0fcc8444611851a2d440d68b5704a213945a1804d01422cf40328661003e12fc1cb8611167e045431d873b06e20bc62848560851b06b45ab825109ca2d0c02680a1167a01943308093003a0e4c1788b4f097e184459f811500f618ec1468e910cbe1cec5aa8b451c92429c2b04611810a096c8998ef515ad0bc605280a3003e0bc4201cc7f06750bc60d68b57072613945a1804d01422cf403280a30cc20f746468b55024210848c9807a851b01940c4824b1a1d094605280a3003e09445a783531901094608f8b4b09ca2d0c02680a1167a01943308093003e06b45ab84bf22420e5c5a380870116023c56b8b3f16a6) (q (ReplayFast.packedGroup 6 0x2d4c1a1832c86af013489680d2865b34ac000821284cb0e54365813515ae0124195832d0686003412d82650d810d36016834500b90cd608b8b3e82fb133c19c40c1849601340609162818701341ee80c302f90bfe25f80a981522d5a15dc0490d8233a431b8d2b0c3e19c4002805f018a0612146c239228d056e0f5815a84f7004459f4213868601720e1d165167d056e0e18212826b056c5ab8135169e0d5c762801b00c104d60ad8b57010e2d1c89d808916a6021459f81351676045c025838906c609ec849903b19da2d345a0833f057633a4367828d05de2d0c0cc868e8577019c3c38b450332413a13dc08916a6021489e8b51026a2cec026827b07ba0f845aa82bb00ca2cf475884351af2119a15dc085167e04d459d808916a6021c5a3913b06c60e2408b804b19d21b3c15d87d1051a33b45a1819916810aee044913916a509ee0428b3f026a2cec0448b53010e2d1c89d83630712045c15d827b21e90aee0438b47227604d459d808916a60e240428b3f022e0d8c0068e8704f70cfc81d8b4c82b7021c5a3815b169e02245a982bb1686448413d415b81122d4c1c6854f010e2d1c89d813516760d5c5a4815b16860bfc033806900ca2d145a88b3d1a4a1e841ee84bd22ce2d2c37f8e2a85ff0d5c0448b53071a021c5a382ff1e922d5217fc08916a60e3409a8b3b0096021c5a3913b010a2cfc08b863d0e120d5c23582ff16a234948b48c8885ff02245a9903b1b81056e1ab84d722b23b940ad82ff067236b40c94135a22a097c0428b3f009a04d408d8119022a2d545a58b3d080244f45a8843506de041414d8e44826b04d48a1432387e62d3a12fc04d01a904d60268135169e2d241ab8eb501a601841fd825f0036320209ac1351a662d3209ac389010a2cfc026833f05d2340c5aa846b1692021459f804d01aa33c41ee8b4b064a0b2c368866902690bbe1c4833f19b10aee1b1913d16a20e240438061051a2d1c00c801b0da607c42b781910e7612f4887427b969e15bc0f88085167e0e2413d8b43223a12fc5a08e590cee19c435a86930ab6084c33a912f0a1207045a58b4503760a64123427b86c609ec34986cf051b0e246998061169a006419f82e9032212f4193427b8ade021459f8da50cea0b245a58b4904c21dca132c11b167d08561a98d9e83d303848a241ad832a022c59f808f16a600465a4824b04ca0984133825d167600445a541a9891e12ea0cbc0d501a60fac1fa901a8153022456b808f168e15f45a4808d032e2d0c0ce81ed167e01340d484bd099e131c2668b4f06c2177428380a90c160d045a684b7168205140c38cd10c3e428407091651676097c80880d4815301340548b55014a340c59d41a98afa09ec5a4419789a2065413286af167505f606a8b3a82970bcc1a6411f8a8a07a2067c11b1ba902a61ca8b4f06a245fa052c08f167e2b5c5a380a5168617f43578b4b05962b5c0708079196a2d042688ce318ae44da052ce992309013600f80a5169e033c59e80a7015201341cb8395071e2d5c5aa8b51086a0bbc1ba404d809a2cec330809302fa06a45ab814b023e2d4c12d8089167e2b5c0708eae823f047c0d68b3e823f02945a7913303522d5c08f8b55032e021456b804d16761984025817d029608546954197832e2d0c0d68b3f010a022c56b819d168d06b60be80a5169e013459d80171aea06b20d4c17d014a2d3c0268b3b051a2d1c0478b5303522cfc6ba8334835306a4146c0a5169e065c5a184bf02fa013459d8661224203d408b8b3f010a023456b911916a505f60528b4f009a2cec0cb8b43023e2d540be811702462cfc5a580850bfa2b5c5ab808d16a644640d4c08b168d05f60be814b05762d5a0bec04d1676065c5a1828d1692092c0be8b4b014a2d3c08f8b55019e2cf402586610c7a18d435a8cdb06460dac0bd83e3168e17f416a8b571b360b1c5a282890352157c0e0915687c72ce40ce840286d7065c5a180cf167a013459d804b0cc20074748876b168a051414e8d991b362d046e881c1059232e45a34323897e441a146c17d1696047c5aa836b220d05f60528b4f009a2cec0cb8b4300961984049824f06d62d5c0a58ce90c6a3374311867107c60c84191817d1daa0a34201d11b168105f60cb8b43009a2cec0258093002e05f4306805303590f8e0268b3b0cc2024c66e804b19d219c43678197168602945a781890316004c0a283271682015c88d436b832e2d0c0528b4f009a2cec0258661097e0aec67481890d9e19c4890818b168e004c047832716a60d0c19a42bb814a2d3c0cb8b43097e153c08f8b55019e2cf400f806700d2075c5a28b51086a0dd428f8f14842b048c8c24197819e2cf4054801f002e00740c781910996402a08fc01d023e2d0c3b0811f168608540268b3b024a02945a783e1019e2cf405480a70cc2024c00e8d110c9e1b5466f806700d200345a28b51065a0a7425e8f05032e147c13785a884a312f40c84215969602945a78093009a2cec10a8d110c9e1b54324811f168604941f0804b0cc2337c0fa916e842b047c1288b42823f013459d8215049e047c5a54215814a2d3c10a8b57097e013459d812507c21984049864b19bd047e08f8b47042a11541258b4905aa464210ac11f168e052c10a808b167d052e0678b3d003e00740a54215823e2d1c0268b3b024a) (ReplayFast.packedGroup 6 0xbcc6a483dd07d212f46408e5f1b6e192a002c00700262cec09a8ad7009a03d40708b3f04b6042c30f834d169a001433b867119821b54061806700d22d1486c8b50818704d456b80131676038459f825b069a2d340248ce91c8e030c5aa8ef1169e0d0c68c8212800b001c0098b3b026a2b5c07a80e1167e096c085861f069a2d340228005001e2d2416b8ea30309001609a8ad7069a2d340268143000a008c10982f3169d042e007813515ae004c59d80f51692038459f82d7000e01240268cd100161b04060811d030a32f459e8143168a374c6cc810b03ba17d2005c06700ca002c5a28b3d1d5a061207ac00f00262cec09a8ad703160b2407a8625035a19a40f4cb3f022e339207ac007026a2b5c02c8159000203d20d6c2d71691062e0648b47000e003c0098b3b026a2b5c03980f5024a045c5aa8b3f04b6056430f8cd103162d3c88c91068317004c59d8117167e096c0928b55023a2cf4003804d1afa062c2728b4c831701141798023028631dc0c383fd097a342a0c4c0131676045c59f825b024a2d5409a8ad7068a3bc45a6415980262cec08b8b3f04b604945aa813515ae413402f8b4d22663bc45a740f581922d1c0038013167604d456b80490d8233a465b8e930c3e19c400283dd00be061c19e8321097a0ce45a7407380262cec09a8ad700ce01940398b45167a3ab432640c9800e003c0098b3b026a2b5c0458b3f022e19345a4824b05aa00240338065224900260098b3b01162cfc08b808f16a604d456b80490d8232dc30f8003005a017c6708b4d06864662003c00f00262cec09a8ad7009206740cd8b4716822d24047808b05aa2d4c59f80e1022e00243608ce90c3e1b3c82680c9169a001c0018cdd19c206041ee873d232d00260098b3b01162cfc08b813515ae03840338065224e0022064c13515ae0134826805b169a0d0c0228b4f0bba352469882f3050e08c4765400f80262cec09a8ad700922d2c091800f168e023c0458b53167e038407a8b43049e353c0648b4081eb003c5a380f51696015609a8ad7196a2d0401581ad00262cec0458b3f01c2023c5a981230092063c8468159168a13540fa86232201003e07a813515ae003c0cf819d049a2d040a78b42801f04d456b804900262cec5a58123031633a433886490d82198c30f80f503862d340f48b43049e344c0c483ff04ba097c25e8055001e084c71d8b4f07ba342a0f4c0f5026a2b5c0f4802b225507a607a801316762d2c091813515ae01240c586c10c3e070c5a6804d196e459459f8cb503d1070e09a8ad7005a070a0c5c0f51696004c59d804d00ce01a4000800b168a2d440c58b4102a241cc5a6824d0386187c668825d196a2d0a12ec24f0309093609a8ad7033a063c5a141c3826a2b5c026834d00b2096c0e1418b81ea004c59d8b4b026a2b5c0cf818b1686093c3c2418b96be03d65a580f51686062c0328b3d00d22d440338b451bc22d2426585cd04ba16a421b902a8317004c59d8123026a2b5c02486c119d2187c33186cf04be062c1268b47169a0d340cf8b411caa1d1c5a784bd05dd097e0098b3b024604d456b8b5304b6023c59f8b4705963392126c0131676048c09a8ad700921b0430f804d0736062c5a3809116920974133819703d32d0489a906b169d065e0a79146831704d456b808b04f503d6125801316762d2c091813515ae012407a8d131a9e06745a08b47011e2d4c064c0090d8233a466e861f0ce2000c007904d00b6062c5a68343097a35245a74009811e2d4c0098b3b026a2b5c0338009168a03247698c83169a189482640f58496004c59d8b4b024604d456b80e1167e096c0458b47033a03d40cb8b4d1a622d3c1a182bb0002002c6a69188832f00b41a683450c6e187c0058cd1030903d600981790b9e089c13e4013826a2b5c024804d04be0f74009808f01162d4c59f80f50d9609340cb916503d22d245a1826307e62d2c5a7811903f20d0c770419786ae2d0c132824d01ea004c0458b3f026a2b5c0248b4904c62d2c08c81f90d82019c0cb8b44849b004c0478b5304be0e241c59161169d065e1ab8b43026a2b5c1268b4903362d04009808f16a63b4c5a6904d0c521bb40cb424d86ae2d0c132824b01ea1ab4009808b167e0a34144824d169604640fc82bc851b0d5c5a180f519a209941258cbd168a1c04009808b167e023c5a9825f07ba04d456b8dd1168205146a78ed50cca01d40fd8b4b16ae17f422e8b5484cb013406940f58026097c09a8ad701ea2d0c0d685cb07d632cc0c7914901eb1b9c30f813515ae03d40cd8b411692065e009808b167e023c5a9825f026a2b5c02683f307d60fd41f785dd032e2d3c63b8b55095e0d0c146866f169a15b487d84ff060612541b840f58026022c59f808f16a6097c1ee813515ae0fcc1f78b4f16aa0e2408d80f503f22d248b68b4a8027097c1918b4706ae2d0c0f6813515ae067412f83dd065a187c3658cd104ca0dac17f818700260ca21b5c25f07ba0cb430f86cb04ca2d1c1ab8b4303da04d456b819d19a201345a98389064a004c0c2824b01a50996196861f168e0d5c5a181ed04be0f7409a8ad706862d4c17f83ef04ca2d52196c04d01a62d1c1ab8b4304be0f74125910903da04d456b819d072a03d408d8b3f04b644cc10983ff000e355c33b40f5826a2b5c02480f505fe))) (q (q (ReplayFast.packedGroup 6 0x1c4438d86a3070a3872272c4471941138e7ea8c5289bf0abc22f44dd8b82119476d8f011d82387a237c715074a1c3c6fa8f8d08dd10ce2d3859f1f0a10cc64744d9818a04d226ac5b920b5133629e85d4899733d42eb44a38bba2f9a0b5c53702d5117e1118ca4887b36f42e94437890e3f22217c5ad090e14ec63c8e1c88430edc7ab8d2c8807118479e4401976e2c9a1ffcbe9177e038459743fd87fa17cc8ca43fd887a10e46b1859f0b463e1478c86071b3614a21fdc5c920510f8e24a8499037d0e460b99014871f019c677406b80d62d645ae437583020dae062825882c306d40b042799d6e09e21abcbd7174e038458e43518502352a19ac3cf0be906a62a185a707720eec63681a907a2091a196c0b710cd042e161810a8653089c7dc43238a8606a217fc5e304461d42170c745057b1ca47e440e98096012407442bb888e3d92146c361075d09ee1c48d7484ef045c0994275890e16dc2cd426f89a20652135c26710ca0a9c431426785560aa4447426596662cd212fcb63178501ae0358b591732073c5d7425d9ab20cca12dc38106f630ea128c5651dd109362e28602842b0b1c30141fb93ee04bc4f44111808200f408841f9834e01520fbc74f0b2a128a04fc09f1e3507ce82d872d1f9107b62a48d8883d314440e1c173002506b604d8100831708b406b418982e601662f980590f26091a0c3c5651ad906165928c39068a30d20c1c01d002e05da01bc03700c105ae1d1857082b714bc3aa40c9816a03220acc0b50f01055e2b28600828f125400c8f50828b421c39741358bb2039430c8764823f37c42b9410b84fe03d616f80cd81160b82064c1710f01031e1538894818726841d189908183115c6ed40b197762e2406f8b2c8153069c1908c2c814b086416f4079892a123c27e40778b8609d413b8eb92022422a039c1f31d210166189831b07b2404a02ac52d1f2101362a885708027152c25d4011860e4102007c0b11f11002e05c8f570f0100260b880b9048d001e1c581270d81001601f855c8007001412580091686004c59d8003196a2d040fb916a800b04d40028003000e2d1c04881f10151001e0048b430006004c59d800f1696001c5a281f71e25001e0078b4b00122d0c0038013167604d456b8005167e0384026815700162cf43ba802b1682335c0ec9068801f023c5a980091686001c0098b3b026a2b5c0028b3f01c2000c03c807503fa46345ab80590c3e42a473f400b853a374c6cc8105089a440a004cb490016004c59d813515ae001459f80e100122d0468286210cda000c0fc8b4b03da2d1c16a821f038205aa005c00303f62d5c0f6857f168d002600181f9169607b45a382d503e62d140fd800916ad001e001813515ae001c5a181ed03f607e40f9819b168e2d5c5a58b4516822d2416a80098afe076410f4007800a2cfc0018079026a2b5c0038b4b03de45445a38b5300220152003c00300f20022002c003011644ec5a34003800a003c5a780070006096c8a6838b0c21001e0528b47026a2b5c0ce80071685000e0028135014a02440058b51167e003c5a7801316762b5c0398b430006187c3238cd106a234943d083dd097a456c3a4400b80262cec09a83930722002a001cb3f00e62d0c0098b3b026a2b5c07080a501222d1c03b8005001e2d3c02c81c306a2000c5a68c711d8e12f41ee90b119061d22039c0772256004c59d813515ae03840528b4700ee428430f86270cfe1a5c0608b451a4201cc5a540c180ee00140078b4f09ae315a003c0a5168e001409a8ad7000e442a052c005001e2d3c047910d16a62d5c1c38b5105f60d4c7624077800a092c03b8b43014a0e2c5aa800f169e0fb48a640a580262cec09a8ad716a6096c0478b3f0e7e2d1a03bc24b001e2d3c03b8013167604d456b8007168202945a9825b011e2cfc5a380e12142187c32380cd07ba345a052c00f169e0e2c1c68b5516ae138c10a400f80262cec09a8389072e0e545a9825b00172d5c0528b54800f053c0c88e5509a245dc5a74005801e00145a18007001344a40098b3b026a2b5c0c78195196a2d040cf8b47011e022c26b8b53167e2d3c0638d74800f00145a1800f00262cec09a8ad7000e03845a48b3f04c2335c752400780262cec00583350016056431386970c3e1b2c0098b3b024a2d5408e8b3d001e00145a1800700122d1c12d80c104d609bc0618b4f01922d0407a8b4502ae0a746cc811f1e0903d689f815a8193096c026814f032e2d3412882ee8187004c59d812516aa047459e82151afa1372060c00b02b2187c33f80131676047459e800f000a2d0c0038009168e04d456b804d01822d140398f128183374c09c8d9a80e7051c3bd400b801e00145a1800700262cec09a8ad7009232dc001802b19ba2d041258cb4800f0134033806900ca2d145a88b3d02ae0a746cc8f05020a151421785f4800b003c0098b3b026a2b5c06186250cd22d2400282c905ae07a2002c13515ae00145a08145001e001c061861f19a20614125800b0cfe03245a3877b168a061c0098b3b00e6366c0c1811d1679002e0098b3b000a2d040a280070186187c66881851692003c09a8ad7009203840608b3f0d820b5c00540c3800a2d040a2813515ae00ac003800f00262cec02c805d01c20cf45a48b3f04b6022c1a68213168e2d345a781891a62) (ReplayFast.packedGroup 6 0x9cc780871113ee0ebc4478ab105ae2b4255bcf9f02d52ac62f183af111e2aea388c5e3156a27a41398e211346162c500813f0ff610344f980d908e7031455442738bc617844fa846513e611844fb84550d462ad44f485e70b2e09cc77489a3111e11cc379c7111e061fea139c5e30bc227d423289f308c227dc22a8ab513d2177c4fe858b1402179c2cb858f0b2a153c2b485fd13f61fec23887110de61ca464d83e5134602ec14190dd04e51a8e2f18ab513d2177c4fe858b140209442b2854109de268c48989fb0302065410e8ab1011a16222c5c5e3156a27a42ef89fd0bc227d4351868f04a215942a0858b0b3a1714325852113f6315c692821d0b12023455b8abd097e2ac2351cb590d4631cc2c5c58f0bc6174c3b1872b156a27a42ef89fd0b1638844d185950bfe153c2b489fb1f92244a5acc5e30bc2112c4fa46a38bc6177c3d589fc8b1717842f189f50bce163c22a84611e3e27da0fbc58f0ba6178c2ef89fd0bc227d422685f50a8627e42f385e50b1617a43ae86a30e36378c0fb8163060e2d2255ac5e30bbe27f42f089f50b1e2ad45008b59089a2d742fa87a50a8a27fc4b08cf91d412d762f18913025217842f189f516b2113455a8a010592177c4fe85e50ff607ec3d2848313fe0e6c7db4b598bc6224255ac5e3059217844fa87fb16b207ec5ae8141156a0a044d186b113e603145548d0f1b423b325aec5e10bc627d41db844b0ff62d644fb82c90bbe27f405b90b91f86102c6c487a513462d5c4f99097111e0ebc0628d03155d2d662f185df13fa17844fa844916b237cc4b04b598bc617844fa84610806177c4fe856513fe3c04156854f0bd2083416686bd0c2e19c25abc5bd04292d562b48e2a96a7118440b4b518132035256ece3d01a909961328adc8983122c2604b4f873632625a6c7650e261d8c30b8b4b9dde3e340b54b3b9676091a5a4c0b70f3a169c85c4b47818a097a5a2ce8d02ed0ade3d28f6882ff088c0bf82b704a92d0e1148ffc8f17112c3c54b41896a17d259fc5510ce12cf61c483249677169c1ed4b398b6214b42a8843c966b17848234b3386c21622597c2ad0a9e3ec2559cab319892c9e15386d0960b14ec2ea4401849e1002579c0b71c1a42e2578ce690d652b5e2da843c809b14b40264acf892a15a478a41b58b4e0f0c0da82a4853f16a414f90a4954f0aa443b4aa5808a35924f2c2a910cd27768528526911f0e7c1d189fe8f27349436f478783022c723a0c7410ae503be2a880ef0ae11ce669c87388d1b0abc82d8de91961074e34681d28f0b43d40068e86886310c4815477b9896310c1bd8b768eef2de4628837b189d1dd61cb832a8ed7082410789a08ec3083c10688468eb3316c1ed464585d2191235ccdad20711916027839719cd190e36090da8c7f16cc6e443c58b520f0e1e283c3004518be4f38a4f055e2892304c30116f5097e5b1825f16ca0e045e4450d871a15bc1d341c98a6e0722211c44509161544211449d888e21521bfc3ad0b110c265798b05022e2bc20d8c545093a06c4291426780ca1dda084c29b21dd03be1bf83770a1902c66588d9300a902be121822d195e034c077807f04922e245bb802f01de2eec04a80b1038202ba058c0ef0162022c61c40b18d66373c5bb80ef1862071c5c4802f17760254057c06d0c5e190c0578085016103be5c48bbb17ce03bc3598caf0492090c2d385a104ce04245bb4267822e037404a8acf15a200bc05786410612190c164862f0cce01b485e81330382099c223876b0d710c2604a80af0c7e191c6b5875881df03bc121822d0d6604240868113089a0412077c08501dd04263598b89010201fc03e8c3917ce2cb401480e3195e090c2d385a11c96307467f8cfd187903be3bd8b89165a00a41248caf0d662eec0588095021203bc0578bcd0c7e191c65a8c1d19f60b1c61e4109971200a404a80af0c8a1894321862f0c7e012412185a10b4e092465786b302122ddc031909d00da07043b587751872310c6e88cb5061230c43048c1c81df090c11682490b4e32bc5c480d3177602540778bcd02122ddc01780af0c8618bc03681c10eea42e2077c0ef010a2cb2077cb89012a09246578029015e18fc32286470cb218943b08c3d19f603bc60e908d18611d8616c87608ef7090c1168caf01a51dd60a98045096e05da3b5c095005e02bc321862f00da071c8528c308ec330e475e819d0eb332d460e475580ce07ac6744749890e387239fc25d09cd1cee1578d45216d1cb62d68fcc8dff14ec44246dd8ad235ea36dc5a50b4603440554211842242cc09b46d3888e238a368c2af05211ade09788968d6b277429789e48d6311942e382148d5f14f447046ad8f6e228c09788b88d2b38d421c46939c3e0fbc6b88c648d1f1594669467f8b42169c8bd45938ad2164a33bc0ff087d19d61d18f808ce7045409946718a723e6a336c39522e1074e29981d28ccb11146fd466180ce430232dc3892305193e10c907a8c9b009c02e464b8a82418231dc549205910a622584288c73041c0d645638a82158a319c5b1178108ce119901e838b177c0e246138b7e3c1a308c5391f45183629c8fa48c170e5c6ff45c185e60bf41ed459b886a119a2b0c0410d6d047608e90ae8abf00fc17a831c8ab71474648454b9cee311a29ec7c3025e22ba1c2c2bb0e1e)) (q (ReplayFast.packedGroup 6 0x10a42308465083216f40bc43ad801607da0e4cd610b51047e0fb83b708960f6c819831b1f0608dc01185a901fa38ca05dc07903ee002c03c80bb082602dc20581f70b7a0edc11485a9016609440a081f70bbe03546b0881d14b2095455480c5137e0b141409036817701e41db81f70392047c7fb80bb0bbe22fa05dc079089617d423087a50a2a02ec302411f823e10620e4c11f00f2072421442558a7a29a20e4c461083105e611482f6823f01e40fb800b0896119479984290b8e0edc1148fef1c8a387c0118cc71bbe3dd205dc2510176047c51a85dd0176094408f8a350b7a07dc16289b1045201e41218cc7101a0ff455580c5144d047e2e88251017607dc16289b1023e08a415680790b32163c49085d30eb61a6c12a8179030228bc2e281c88177047c0fb822900f2100c1d680bb0ba21412201c0bb0ba2171428243f98a86362205dc11f03ee0b1412880bb0b3a17142de85f9032a29d44e18a7b126e365c0c0820f043e2b0a05dc11f03ee08a416282ad00f216642c785e90176270c53d8937041e0b3435d869f04aa05e40c08a75039315a424a85a91e2a141c1de87928177047c0fb822900f202ec0e483ad892a0dfe1db85a8839324d40fb82c51382047c15685990b1e29cc0c082550d3e1aec7c983ad130102ee03c811f03ee0b1415685990b1e17a405d87f30fa2083c16686bb0d7a1a7c30b8255039206045a98b55103502ee03c81f704520b1415685e50bd20dfc10782cd0d761af434f861707f202ec4dc8f73080502ee15680790b32163c12a8257194a060405d83fd14a6295c23090c687fb0ef423284051b7216a21fcc5e9055a083c16686bd0c2e07221d6c0790a8a36221bfc07903ee08a41bf81ff041a23e475d86e102e205b407e8d2307890dfe0fb82c5120a0ab42cc85e9059a1aec35e869f0c2e32940e4892b081a24ba15cc5691b1d047e0fb82c5055a01e412885df0b3217a451889bf14ee047c6698a591266083c16686bb0d3e329440e41d588c217fa08fc5df14ee094451882ad0a9e177c2f285e91266083c08f40798bc2177c530807914c615046ad88b6830f055c0c38d1f0b421674151859b0a4101e62f0825114520ae403c85e10bbe29841d681f680f3178415c807919460ab42b681d514ba094451485e50bd20b3435e86171efe15da03cc56d057217840ea8a5d04a228a42ef8a6103ee163c53285d30ec6185c03c8d9712ee3dfc62c42b98bc2094451485df14c207dc2a785690aca297c531837f14ca0ae416283fc86ff17842ef84fd14c10ae615c85e10bbe29840fb851b1b190ae60ea8fd7057217dc2f085df14c21594531856914be153c1288a2903ee163c2ca8525036625dc33887450e52130c0bc837f1e4e0fe413e83fc86ff17841bf81f68a4b17842ef8a610aca298c2b48a5f0a9e094451481f705420dfe11783fc857317842ef8a610aca298c2a78f01057229920eac5e10bbe29841bf85bd14ca075427ec54f0aca0ae453141d58bc2177c53081f706fe16746cb897704a228a42de8a650b9226dc2e28a5f0b8e294423487990f2e163c2f285e90b1615b410685250572174c7d681fd056a155c3ae87670d821a2435f866305a607542a184fc83ab17942f485210a46394c1b781a5003e075406d8381155a0314099458b8bc2177c5308a630a823fd445b45258b1e17a4795437f8bc20dfc2098a6487fb26dc49685e50b2a083c3a08fc886ff17841288a290bbe29842c785e907fa298c2b2854102ae0ab41bf81ff0c290ff62f082511452177c53081f70b1e17a42e987670d7e0ae42a78601055a0b341d6c20d12ee15140d98d970a4a0af624d836e8573163c2f082511452179421e820f125909460fb85df0b1e17942f082c104a20ae42308a61057a29941d6860102ae153c531843d027e3baa1d6c2b9057a07dc16085c5027e0b8c10e85048573178415c82bd14ca177c5308a5d04a211540fb85e70b1e0eb42d0859d0b8e17dc647859b0a4232642a08f7e875b178415c82bd14ca177c5308a5d04a211540fb82c10bce163c2f2860102ae153c531843d0ba607fc3b282e30e2604a423842bda1a207da15cc1f721a20944232841884a309440fb8f9505823c0420c42739f0a167c160824d0c0a3bb47988449226210e2128c1f7058209343028eed1e62177c2f0844f0bea145c5309131085107de12885e30bbe27f42f089f503ee27dc2308b5504e604a424183ad0a0909462f18ab513d217844fa81f713ee09cc09484830bba41120fbc5e30bbe27f455a89e903ee0af450083fd0b8a27ec12889a30ada09cc2f385990b1e16542e987630eb61d94395869b0e26244c0c08fc904aa07f483f811905710ff62a085650bce163c2ff8455043a2d3c2c442bd8bc62ad44f485df13fa07dc12889a309de244c4fd8181032a177456341f78bc627fc2ef89fd111e07dc1fe8a010b16181422a82bc87fb3c0465184550a9e2adc77741f78bc62ad44f482c3134607dc22a85e113ea11944f989ff0b2e1bcc77742bd8bc6179c2c78c99140107de2f1888f08d20ebc4ff85df13fa17844fa8ad5057a28040fb858b19a60ff44f98ecd1ae22abc69283e115a5162e2a7856913f632c46dd816a857b178c55a89e90586268c4ff85df13fa165479e90c70a9e27ec0b58745057a244a139c5e3156a27a42c58a010d46) (ReplayFast.packedGroup 6 0x1a2445a82230b560ecc03c88bf06d212240d3873489a3224420fc41f021d0ff61fe85028907043c077848308e622ea241c8bb083f02dc241410f883e043c41044cd9d3e0ada261c53b01de14ac6c4853f0a6225ec3518a6e883f130c20f42b788a60ada261c4c301de043c22787a5103a101c40a85b31d1a1f947a687d08987043c40c441f821e0a4a12ac2551d3e1342149c0ef08e61eda060c369018107ee7f28780821f07ec2f7810f0526230c45188b9088622dc71c82ad0832171c23286028527043c08fc47301dd043e20381fb088203bc746810f118622ec45a88670bae1d743528731023e21f43d288bf1fd2213a08fc0ef08823a342e4811f058a3dd47bb8f2f193a394208fc5c910ce22ec2f780ef1122047c45f81a70a1e36142a78e5103aa0ab445b841f0525043e07784411d1a1e947b480b7021d07ee0fd80ef00f211cc46188bb11461ab445c84cd098621f463085b519ee1d942ea88670e2643b4746847108aa38b445e8f4502c60f543c044cd8a7622ea261c0791c0e1764876876520be3cba239c453016e1e947468f690f5210641da83db213211460828f88857b0ab422f411f8aca150408f827388e60af20fdc0ef089e3a34203807903f6230c45d88b50b32219c2d984cc83f703bc05b8451021f15ec230810e82f3031473740ef898605e407786bd0496102c06c841303f61edc45a80c511720a141d783a3177509662dd85ad00f2115c1d98c9b0de21be438a82ff18aa2794244848706ca22fc3a588bc82f305e40fd83bb02f203bc30a86bd080e07ec3db88b50bae1d8c3ad872b0d36111445b827308c2224422f82ad049a096235ec0ef03f61a26085887c8c2b07ec461417982f2130e0fd88c0851715ac300417982f207ec461828b09850ec638c87250a1d0a2e0fd8937118603bc085887d0b6a174c3ae871b0e620a2c1608b43034a0ec42e286010a9e15a428788be8763069445e8055117e06cc35e884e851707ec49b88c301de042c43e85b50f6e174c3ad869b0ec61cac448828b117209642e28b4c84b3088c0fd88c30b6a24dc45e8487109e416c0c08fc9055a09642a780c51ada22d2145c10b10fa224411189e50b6a174c3ad869b0eba1cc42d68079089e101c2fa88b50a8a329445f8fbd051612246c281630ea20d941b48e1b076219dc45b437d876a3fba0e6c455055a0932077c1fb114603bc20981fb126e230445c86ad0d12213a077c1fb118624dc2ec87650e2623040e680ef11721ab427240ef918617643b18617118216b403c8407116a16cc0778f1d0c2a0a1c4bc886718fa31640b1837d1b8d25e622788c10a6a17d42a288bf12673644633461592663cba077c8c3080e22d42d9844f0bb21d8c30b875d0e6214d42cc85f5045200242a28615117e0f2c05984891b8a03bc45e89758b8a3fb20e6c50703f624dc2d6841309a201e446088b90d5a14d40e6493783f622ea499c461088a22da411c8b90f6e1e4c45a458b834e36121ddc44711710ee61ed8b3b07760ee4411455788ca155a268d0ed0b1627a2263c4d1098e3eea303c5c50ad2181a497cb61173a072c5d841fb816e07ea3bdc77b125b24b41bc837716e524b6620838116e9099613288f995c20ddc1c08ade83f707ec283888f88a604e408980810f4d1e6622987988f5302dc22984190f333bdc8034483827a405c0418e230906043a0fdc1fb1f8a141a3cbc0b70d651cfe4bc895512ea1e4c3f241fb8a0e114c05b8fc3081617d429584130e7e16b45ab84551f1239341ed830703f601e43cb8a331c1e28aa3cbc0ed00f21b442238e0f1c1604bc40f46d193ee205c4dc8a53055e1b446f6845e83f709542a281fb054e28cc5158a311dde3f4471241fb93fe1fec4fe89f703f638947e884e48e7f27e45168a670e7e26ec52a88190f270abc0978cab08bd1d2e2a286dc8e83110c85f473f93f20a9c5164723834e45f212ac25513d20aac4b0413b8b46169c39f410f88a61c8c09d8f43021d1c8e22983db08f635e4087803f212a041238fc101035a060c3c0471188ce3e1221cc433153a10e2139c46104e51bce2a78fc88dc315942338f3c8d7b22f477388668d4706cc15e46938e4e3f22228c4511d7e0ada344c3a30a6a083c2bb874b0e261392319c2290b7a0b143d446158d661e040ee8f75050d179e14386b28bcb115c2654599a1d6228a2cbc6dd092a165669284e68b1f11343d2458b854e228a2b1c5651a3e17fc2cf859d0b9210ec6cd864a8aaf171c349411f8aca11840ea811f1a3e167c2e4864b1b3641e2131c26301b114f60a8864a8a4b16941158521836e192a28cc5670a05145e24a8c6a89fb0fb479141d383a63a12261c0791c0d129e77381670412074e0e9872288e7419481590a4857b350415e864a87fb1a842b385c5092a0ff42b14403892a158c644840306dd10360b1864e880700847a843fd991240ac1a343ad99120d1a12ac2a9054e25b2128c2a90c6507de2e285690c0105e629b853b14e1047e22484610b46167421c851903a902ee28b860480f301e41d6817904a2177c03c80bb03ee047c35388be84a3177c53785df103a01e41db844b01760f6c183825103ee163c2f285950f02058c253871f0ec6174c53c841308163e847e3825514b226fc06c814108e505e603c844b0f5607dc03c83b7089602ec1ed831d05ea))))) (q (q (q (ReplayFast.packedGroup 6 0x86e2da85d1050e174c3ae871b1d0a058c1208c7d0a92086c33f81e2945b16d42e882870ba61d7438d8e8502c64032515c2a710f128a61558860944f153c1568fe68f631ec443d4a21916204bc47141e99c3607a400985a500111e4e15387928d1b16c4346445d8716117250ccfa710291ea62d087a89403007c81049ff853219fa0c5c26d03150a0e14e8c9c80ef0a0c03b41f38b7207ca4fec049196d27ee2d590ba93f30544834415b8bbe056a13ac5ad04e927d608d8d4688bb046c22e49e98a8a438a4f2c53b1c25273608d90c2898316dc26040b5970202d235ac6b50a6a14b44ed49c9855a3ec24e1c6af0a5e26fe45587bf025e23723d8c883025e1ec24ddd0772086035a2cac873055222720fdc26b045217b47af8485092e123424c83fd03f616524dbc2ab054e1f8248ec2a710f216d44db44d98f6a0a9c3d940c7854e225c43c88930f663e7435b80c7123a13624dcc8af055621ca4dbc5d30eba1c6c80149b18b3e04ea4d1c2a7113925de2e585a512ee40624c0c37109851ea62d387a920f125fe87e8e0692f317144bc497b80123cda1e8c317061e386c45a901307a23d2a008c01115e525e676484a692ef0cc4273496d87660bfa4b3c461042925862e28d8d1dba093464e86008dfb1bf4425495591320aa44374937926e22624a7c89f055221d249bc2a71155205605b8b49217205d440a4931911623c443a88b11d2a227a490cd6f0b512476056878a922716cc2da89cc920b14c454945918b2211d209cc1391fe1230e2f185df123922f62ea88218b6220822cac5951155226e43882a9113522ee0848b6f048522de05b8af3048622d618b830f203122461de8bc51edd02d61208249016a4062447c22918fa3244150487d888e220a411c44711c120862d985b513912066222844715190756224859d03a920560b78c5a8f6f111446c47a988c20424301474b862608ac1fe473f888a234a1e0c3c118d91cd62f185df14411bf615488468de3069c14746e18eb21b4622784188c2b12c430a46958bc6177c4b341d58b46118434a81d4854717241628f751bc20a8a35ec2172079044e01e804102251ab63548e3519a51aa62328d728d470ab47c946898136324a319c94f11f9187604786548c2b0f242d445d78d5a228c4338ca7109d1666636849106511656155886e8af714ec82e401b8042006c0bb432d8bc60cb2287c3b508091346397814502ed130e1db844b087f19dc04d843e894f316c2d44335866a16a2252c3cb0b51120e00d8dcc88e7422c76e441f9a5e451a1fec0b907f9047e2f1811e87fb02cc01142a3845e0a8c845827c877707bc003432d8bbe286212ac52f0949047e1548f52821f16546bd40ef823e042c087811f21a20eec077811f021e16f4142840b01b210ac1fe81bb04aa108410e8ff10492021403f832d00d60b0c58b87d1018a24aa161cb17120909561dd80ef021e047c14283fd058610ac277840b01b20dcc12a43fd8a4a43243d243bb81de047c08785491d1a08641428e7307aa0234124807f0dc605b40f28565037d0b0e08f810f052302dc447411f821e047c14882959e5e0b1431991411db90a46077811f021e0a4420984cd08963a342de82290842130c12383bb065a22ec2d688a3109e01e445c8f3f0f6d0a46087840b0522047c08785bd01de08a414a84cd0e3e1b846498ddd07961e02148c10f08160a4215bcd5919010a4608780ef023e13bc0ca86a306e63a7c06c8255852222da08fc0ef021e16f412a82b7076e047c2108281044e102c37284ef0166035413c42b7821e03bc12a82950586047c7e1840b09de1b844518891109e219c45f84a711790956161811f021e16f4077841f076e1ac421080d909de41b412a8a2f124226c4802896d0302059c5cb425581de043c2de8295083e047c16186b1084211cc12a82b70a7611cc2258079016e2d247c4830701da1b441fe873f088e059c63d447381b227a44fb89a3122625843fd89f302ce082409780c51726022c5cd441f821e0a54206840b021d10361638fd687fb24143e88793125509ce2b2854104e50b0e08f80ef04aa043c51689f912f624c416189bb1f8622ea161c209055e0b3430e86bb034a069c34f8a6f216e40c453642958826043a08fc0ef021e0a5408f42b79146208c43e42959d3e3a342208891052a0f547d0429584aa13bc2d68079114622f4427887d216e14ec86b411f81de3a7c45d410f823e0a54077810f056e230a0c3c5650a82061a149c44b087d047e08788c30526047a14ac10f01de3a7c4614293821e107c4614291917a21f445f88b50f6e213c12cc369018a06045d5410f81de043c12c82c105290966241853b04b20a440778079052611cc2da83bb112222dc0f689e50ba9096608780ef04b20b0c14ac6a10a050a4e08780ef08e61a2212cc0ef052a0a44239825913ca21f414885b501de11cc03c86fd1171096614884d10b6a03bc7468441021e0a4423982950836120c45c829304b222d42e383b507fa22fc8bd840d1f791346077847310f90a56148811f11210a46241841f09a203bc087844f1d1a2794203810b0f4a143c1488689044622fc45b81a7076e118483c842901da0d9414a86a91b090a46203909b12ee25fc4aa83b708c241e421480ed06ca174c3ae86a50e620a4479a8ffe8a1f3a34085909b10ce) (q (ReplayFast.packedGroup 6 0x15dc83f81f10236332a0ebcc911dd906ae50083c320021a9c1e28303004506268198b3b0636404a0bfc6a31b1905ee2e287a90b5105960b69012826b06240b981e90f1240cc18d901881d308d40d780cb835a0a92063c173062a07a205ec0bd018e222405e80c70bb21d7438d85d1050e02d44ed853b0021031e05e85d1050e16d42e987670d7e031c40887db01961fb47c982ad055e223c40340cb817a031c40887db0ba20a1c3e181c10efe16d42e9875b0d361d7437c86a50f2e201c1538223055e2c9c8079057051e05fc12b8cad02f606ac04b86830d0a0e3c324865f0cd2032c078813306ce3152063c5b50ba61d9c35f80bd01d2031c4dc8165026a0abc44e80bd0b6a174c3b386bf01d2031c4dc8165026a0ab42e88287111d05a60208ece826b0b3442d820910e5031e07485b50ba61d9c35f80bd02ca031c42d81351346227415782cd041e23c209ac0bd01d205940638549192e1abc807889c818f174414380bd01d2059435980ad18fa05cc65a812b018e16d42e987670d7e1d9430c85d10d5e05041a6813501d62f5c0ce824f05a1059607480bd115d04ae2a48e6881d3174414380e903f50046008900c817b02f40b282b3025628a415a8f7b02d2075a15ac12b0bb21d9c35f80bd02ca0acc15a884905de329c71887b085df02f40b282b310c10ad642488611bde2212095c12b056705942e8821b850e07ee05a867e83af17643b386bf0ec6185c48688f7041a19c459f82cd0a9e272448541658ba20a1c1c8816501d202f42e8828703ae1ad442481690bda28ac499888483af15240b285d90ece1afc07480bd0ba20a1c64b81410f6228cc51582d30a6221244428e9714a905a62ec87670d7e1d8c30b888b041e2ce42b982cd165e221a0b2c0e9025702f443d40e98ba20a1c05a85d1050e3a7c2e884c4817b07ec10d80bd05de1ed43e2852d0b6a174c3b386bf0ec6185c3b087ad0f5e2ce42b98f93165e1f0205ec21b017a07ec07482b305de087c29685b50ba61d9c35f87630c2e1cac2e88287056a113c0b2820f1f9615cc095854f0aaa075c203816913923e4a0b4c869018a05a20b2c165168231f215ac5d1050e087c29685b50ba61d9c35f87630c2e1cac3ae86a502820ad41078fcb0ae604ac5ef855503ae04bc24684ed10da294c74a8f5f04521ada15ac5b50ba61d9c35f90f11d42211a159c0e9043602f417782b30822213443288a307421842159c5b50ba61d9c35f87630e5621347e582b30bae219445483a50c210ace27688ac81d303a4299821b03f60bbc2da85d30ec619f43ae86a50ba20a1c208885d118221d4498805704123ea463e40e98a660bbc10d80bd03f616d42e987670d7e288480786430f06317421382b3056a1d9430c80e90ba20a1c0a08553083214141148645891a3d7a321c85d194e25a22a9c4a1067a0c541b0836306a62f8c5f38b0b17ca00b41c482e90c8514ce10d81fb11610bbe05e85d1050e17441c842eb874620d20ebc50503ae0cf41a9835b186e191461a412b856a04ac168421b817a174414380b482d303645da40b595e60c4c05a416590961bc442340bd817a07ec063c5d10822141a05ec5b50ba61d7438d85d1050e086c05e87b5018e3a143df40c782c631f426c8a2f0f6502f62e8828703f6086c1a68141017a031c4df850709fe0d8c1b0835306b60cf425e8b0b17ce2f945f1805305de0ba436686c50619031e2e882870b6a174c3ae871b1d0a058c63e8e25060e0d343b386bf0eb61bbc0b2820f018e28bc35b82d2818f031c48e840901dd059662f8a2f113d02f60fd821b0b6a174c3b28713017a291c51f89bf09c902f62e8828703f6086c1a685b50ba614bc3ae871b1d0a22c40b481650e621e34712848902c616d42e987650c321d8c30b875d0bbe17442d588a9202a090405682210ea20bac0b583a30aaa154c2bb80bd033e039a1a6c14121e2141c27f836306c20d6c1a984bd16162f9c5f18be5069a346c17744c5916e141a10dc5d103f628b428341fb8ba20a1c10d8a3514c607ec3c385df0a6616d42e985d10722218c3b1872b10ce13a443884c509161bcc3b848638bbe14cc4234787946a05040fd8a630ba20a1c10d83910b6a174c3b386bf0bbe175c3c38a5f10c614cc3d7486380ae04bc2da85d30ece1afc8078ca71616218c6768c7c8f0f16d42e987670d7e174414390f1108e403c6e1884b055a223a0fdc5d1050e086c51a8a63072238c44268a5314a21ed445180570ba20a1c13581fb18fa32d445680370f0d298e27b821a94c334d484e4a5f8bbe21b4299c2ab0a6637f42208e08872305cc1c88a5d9cc61d2e3a5824094b30c4c80c44c590e221a424581810642131252acbcf03fe06640f1908d17ad294e2e8841894a33d642ef85311c0d28d610d84531c1128b62e888ab850e22da437c22306e9086e2e88287043628b451a8a5111562264378886e94a316d42e987670d7e31f435980411d9e363415688ab10de3e4c42b4a358a92325c10d8a2d1156174414389bf201e2264519c54915e128b62e882871d3e19fe80680b7154a2bca10dc21b082231843ae871b200603ba10dc5df0a5e19fc516821b0ba20a1c2da8fbd02c631f41358dfd21ca28be63087670d7e1d6c34d85b5055e403c82b82cd033243c233fc21b145a16d42e9875d0e363a1443281671099) (ReplayFast.packedGroup 6 0x140a285c7df0c22243a249c547092612ea1c7c071050a10640388285052612ac2818e1b071d12ae2a384bb0b4a1244255429380e2142c142829302de141a285c071050a0a4c00c85050042404c11584d787963db2189c81f0746205a149c07105260a14283831b096e0c4c1fe9012871f113c1c78b3a89570ff412342938526386c03882850a0e141474185f303120e3e05c823b12f10a4e03882850a0e0bbc20c40718aa601c2039c39f074220e2038c07100e60924149836787aa1e92149c07300e20924149850706ce0c8a149c2490172090411585a50b42169c63e872f1c960f5c1ea83231be617d428084c10526349426781b70a510a4e2d285a7060a1454792407380e601c42a08c97083201c4039838f09ea0a4c00d85411b121e942ed83c707aa1acc12185a506de2772149c5650dc501ce0398071052612dc2838501095613461e98df2852701c414985070a86131223ed08d04de418a149c07100e611f425585010a8617d42278339075e32d44dd83d5015e07cc14983a3117112ae65a849509d6006c2b4861288fb01cc038854502e6141c28084950b7e32d42b4810e80e701c403982270a0e14140d48daa80e7089c82985c307aa0f2c2d48c771be6123c268407180e209241eb8072868715e487b407380e60d0c09f82e487230dcc3bd434380e601c4120808f0f520dcc040877a83c30d0c58e407180e2142c039844f072238240f043918a1601cc038844f09ae08f405983911c6203ba1c8c3910796104c2278e09094a140c26981f286432bec19084aa872311f41c840b1834e02c2285c073089e2d047554337810233ca039c33704920f5c19b8073049210641ea84ef09ea160419c81f301dd12ae5808afc866f0cdc20c438f8b0e195219bc07309de01c427a801b066e01cc03884f5071e03bc27a81e103e50e3e2c3808d0f4d078602283d71ac9029616f81e105c901c603884ab014a104c1c741e180fe27fc0f040a580e212ac039c4190ba20b2403982d080e305b403882190a9239cc052807f011a0794694858880e301c40b9850089834064321407182e205b426080711ce6029462d854900fe02340f2858913fe37da26bce0d07b5131664b841889830864038c173214603bc164807105a1072e5cb8ba503962d6a259cecf09650d0e60c8343183911ce69284cf0dbd098e1318472896735842914301860237da255c64f014a27fc120447d8b0a11f2252c04118ee16a42b0849102ed12062ca897e87ff134c12e439189020b921a6cad916360e0458c4321868a0d045e343038086011412442ef889e2d02038c07300e10b663ef893f168e243a038c0710a0a141c20c80ff091a113c2fa84b5167608ec2e2905081ff113c73e4071883201c4240904480e3106422785530bea14142838d77096612d40f9824118fa092469284cf045606f405c80ff00e224b2161c845151626844f380c5125d07ce2a584c51d022cb207fcc4d1896142c6184073882601cc209828521a2042c07780ff137613ac1568195052615ac0f9810b01fe0ab4868828501de13ac4dd8195052615542a9834d1e7a0b0c16c8ae707fe0f542a885f5137a25f4062839085870b9404684670606362406284b505850a4e539881f1382296c73a893482f308a4054c6b3092e1292039c28521a2042c05481790c3a13ac07f88bb085601cc149832109560bba190c893119221a42eb885081ff0a1481f8ff280e70a140bc84eb0c3a03fc2a980a9021626ec86888bb08560a4c2a785fd1d9a01cc19084ab837e27fc2554321850a1874177c285042e0b9403f81e102da05c462d8df7047a0e840574073837601cc06281c5110a21842eb8848838b269c4a990e703890a4e24b829282f303fc14285530152042c4dd90d1067214041a681bb02f2232c2a8856b0d4505e60dd81790aa21304190868b0e4e2cac062873100ae23dc0fc890082f30bbc443817910e10bbe4d482ef123503fe14285530152434433f861d063e0e9459680af01660f5c6218341188e132426784d701fe0a4a33fc0a9050a0ce43dc867f0ad6312419087c08d4730cc43481a711251a2e2b58bbe8d0b1694182467f8aa21f02054c8cd050a154c08587c5015219fc062888a8cff0a1430e810b1376434457c8bbb06862ee407a8497099e135c45d829281530a1408589bb21a20ce4280834d037602a2149c5bd1e7a3c54692813b0526119a24bc5a5092e1264321c3fd048502a605480c517622ee41908642815326b44f080a912b5190e50e89988c23031449f439d818a277a039c4bd15f22ec45c88bbb177a015c1ce8343024201cc5dc84d7174d175e105816703a507ce49589f3136a07cc52b455590361fcc3e881f30ff5154e01a8ced049114ce41d80c513b1131661f833f165107ce245855103e50b4625182d0895705b412044a3882a23ca213c5fd068d0d9e25b874a85a30b441b388f2872312d425984ab048231f4124822b037a02e46d4892e871f0d34283436791e222fc20988e108260a141d2885b0f86015c1b382e5010e0a345964367810a0234596434d9cc60f5c09a4303977e2eec2b78bb485df015c66642d185a22932170c2e102d50b4620a841314960ebc5188a43074a1abc0a084a2856b111443542b3888a225212bc68b0d61093e10481d2846b28ac43d41e9874614dc0b584e51dde))) (q (q (ReplayFast.packedGroup 6 0x10944ef4515944a211452789e715161e4c54c450f89fa0e1426b44fd8be21de435f8ea112d60abc4ae438f871e2a5226bc80b055e1fda189d009004501ce039831284270ad4703402b8056084a266c31b1f1d13267ad8fbd1045127e703873f1046127c40c44b984e6167429041e583ca0ff2258c12f10d906260c48e06893f16c47de44978ad2124e2e282c70c0110fe1db844b016e10fa213c44b0812155a20fc5e10bc622521e6c5c70d1e09ca1e0c223090e3a2205dc0bb05410efe41988251b1620b21d0c96b0fe21e4c4c3438f907a277c50d8793150d0e1609788e486fb06b47b343439e8a20621a0cea1041a2aca198c8b516750c261ec826501be097a16fc2df10890aa6154830886370c6c52c43219436069c4cb428596160a145f142a985520aac4f8430992d60a9c4b941e78b4e1a120f1c1e703c5044e1d0811285f30c8c2a1855d13b90b7e4f380c515150a161a08be484ff16b479441e586da130a07fc821027a174c07f875d0bd217842f18de3141504f609e80dc831f17842f18a10831317842f18a0a827b17842f18a0e81ff174c2ea875d0e3625546e5889a80c33ef46c3883e807b14dc29d853f1329006645e894f0b2a365444d4003800603fc01e827f050a00dc81d803500c2091c00c818f0b4a04f40c4854709750626281856709fa38b209ec03d000600dc01a8059027900f62a98003807a000c09c80b501fe102c28340a58a8a02920a2caa71141041625585d4819b08f46ac403d81fe102c01e850501fe033401e82270311033607f840b01990376369894f0ba9033601e850500060374215803d028a090c12480ff0a0e05d408280cc828b03fc01e8145047a06263228506828b000c12080b901fe10ac07a8105a03208b408240dd807a03742828003048608b412480ff0a0e05d463682df196a041606983cc81bb037411e822b007a000c07f83fd0a0a16942d083b506620f5c28383bf06460b7c1b9842702123b3206ec0b30172000c07f824101ba05cc17c40dd8006090405980ff076a171c252403d81fe102c10e800301fe0ed401e872f20a6051411385cf1c5231dc05983d5092e14446b0849f1d1a006a01ec00301fe00f41e983d71c123a347f18248807b000c21580ff00060b7c01e88bb05ca41d42e380dd011a01fc0828c890ef504161da84050bfa16242a38343092e140a06eccc70de900f6867800381ba041407f803d020a2864001413d850a141a09dc5451ab50416142850700060374229909901fe02dc26687a51f121e6408240dd800603fc1da8d06808f340c301403d847212c401e400381fe037411c80470005037600180dd00b1040642e885f109214dc56b40dd81fe0a14001823b0c8a04ea001c00305aa0a1428186a10a0d025605c837c808f12bc01ecf271f5e0f02001c0ff080e000a00bc0170641000e0238003011a08e407f83b5007a12bc793403d81fe0ed411f8239050a140c28385cb007a3f8c4bd83da807b17cc6fb8588804b0ef47934003808e000c25782391f1e03fa00bc189161a0374249400381fe0a1428185cb008e08e40019099083d000e07f83b504fe011c14282e3196a140c2e5813d047e08e41ee82c90f160dcc7af8df70992079400b8025007a05c467881011922143c22a80ef0006025402b87bf09ae0c7a04ac38510bd000e1848003012a2c7c590837b15b502561c780950972037432044b996122c3c5888b150c162c1a1c7cafd15ee2bfc581860b15e90e1642b838510a9079628383b507b617cc2818df70b12172c63b82e302ee020c69381e4827b011c11c80ff076a04f42478f268313037c0c4838e892739c457643d9971e2e345c5400395ca000c5718aef15d22bac1cb91050daa3a6a1c7cb8306822e120c4c0e301c22df41a08b7e827b011c07f8239027a0a14281413d892a3d7a023c28504fe03fc09e82470b4e16842d2822b00b2011c046818f0a0e06241e9838f0be906261ed85f30a321622023c13d008e016602c8188808f0a14023850701fe04f4142827f048e08ac0c783d30bea16942d0838f868615e41f685fe808f0a1409e82470b4e0f6c2f9827f05c608b4678822b031e168407f850307b2011c28380830b12133c1c743d9848e08b46789013079b16844bb8331071f17f428742f986fa140a149ce8d0a0d04f614280b91c3603fc1da823b1fde04ee28285031c120f641c740ff80e20a4403880b70832114c07f8815031212e47fa40ff81fe141a089ca7b074629aa07fc071022604ec14280b5022601c409d8453050a03fc806413b80e2106422980b7202e382401f831d05e6114c704813b1d7e3f8209dc4531c1202dc80b803f063a0be48298d2f031e1e742d08343192d044e09d811300e202dc2e08332822704ec0388113050a2bca089c0710832382405b8b49217204f41dc859f0b46044c2fa8681068504ee229807081ff3a347f0407180e20a1407f823f027605bc25b81750dc104ee03880ff04720a4c142813b079a3a3407f8fe102750f360228503079a42647a5413b80e203fc11f82850a060a4c24983db0b3e17d42bc86a119ae04ea255c5951f7a2552249c071050a1b421c7c493095503fe1c7807105260a1420c83d7079203fc12385a10b4a39e469885790a060d1c35044d7870a1f1a1c7c293071e0084038801920260a14115849309ae) (ReplayFast.packedGroup 6 0x16942d085a70a4a0c8c17c83190a090556026822d02aa08f4636844f2065055602685a502aa06ee2a3831b09750556208850481570c6c191404d809a0aa412080030156010419684f7003606ec6e7817702aa192c4c084b8827b04f417043378dfa230c2ea432d89fe0aa4026861d015609046e780b3066e0104001816f062a316c252832d072212d46c440b1816217bc240432da0c617e407a42d78a6e14fc47e42a983760aa419642d3828243c42858b94855302ac02681bb05ae0aa4308844b017209ac05e88210aca15042b18419096611541d5858903fe0d9c1698f590baa178c55f891113de059c4af42d3904209ac2e9875d0ece1c6c35f82d321e226fc8488ee709621eba1b3c5eb06ce14ec51f89bf099628e21b3c26b0ba61d9c35f82d30a7626fa154c4ff043e0d9c05e85571ee214541d088b31eba0aa41068ac886cf07940b78323062a14121a1c0bd11e50b5e16b81bb0c150cb645985790f8d0b5e27f80ab07aa01343d582d6837706ec190c4110a0506ee30d81ba8397174c3ad869b039614dc2ea86130b7d072e4b88969133242dc4ad41bb809a02ac0e583210a8e0a5c05e887706e623cc0dd832d034e2282196cc2f06d2236a190c43b05af087c05e85571efa22cc47a885f041e2b2446d84450891072e2a18c96809b02ac026862f032a0d0c1b3868105ae1bec01d823f20ee10fc4c08365004206f442f832110ee059c47984890396069c28987330e3a3a120e5ca1f135e202c0e58a0686432a6c54389df107a0c840c080c517490b5e143800306ce1a0441086fb007610fc6c483650ba61d743ad87650e621a6c389858b065a190434a868b0d0a17bc2ca8fff0a9e0b5c1b0858306c6024216bc12905ae3f9c238468b8fd626344c1895910de2592320c5d30eba1c6c0b38ee71d0a23b2196c6fb12aa3d6c1968e068b17174c3ae87310df61bf446188470c82162c342c4470ba9162e4a5858b12311a062a08d8886cf1a041b384ab90ee23ac42f81670955190e37d86428d0320841ea85f50f4a14ac25585d30eb61bbc321864f02ce19fe43687af10d62184332cf9d10d1195616b8fb28c9f43f44aa86408c87174c3ae873121fa1bf442386410c863d8c2ea4643929624646fc89408c833d6c70342d585aa15ac7da4343809a13fa07fc03d068603fa0c4c03d12aa3d6c0c445cb893a172a2f4cbfb17de067458c404d815608fc14380030c5e13dc18a8323133a013425182e110bd0ace159895d133617a44c842b38566287c54489e3152e069c06283a317650b8647a88ef09161544159895d05c22642159c20b0aa215cc3a187450e621ca40fc8fcb135d013641082b3129e226c2ca86fd0ba615443b1843d0e56185c7e5804d07462562159c2b3016210fc1b285d90eba1cc43068e070da6208c70c8f608c1b178c2ef86950e6a183450a41cb818a06040e540b1a1fa02c2159c8210b56230c058843f06ca17643ae87310e2a03744118e1910b102c670387b7056a0acc41180b1103118be143861b8822000a309c20f159518462a38d888c17182c2c6c0bd116621dc42f82090b19182e16384671a3d1636450888d0e4623ca121c8db11e6199446740ab8156090a259c183096510f6105843c8157163405545f1908a1f7c42087f7107617a62a8848b05c11636143800306b61e2a25cc163097212aa2c0c8f118ce23a209ec53f0a6e2682055c243050e000c1238163082204f405584f709571bec1a184ab10ee1f1c47588e510be23cc2c087191d09160634d858113aa2a445088a81044616e41ba45818e4a1bbc6fc89af1f3a281a255c6fb21fa208425588bc815704f41218287133a000c208824702c602ac1a180ff068643f40018145094615c6475848904fd02ae1218287027a03640018247020605bc0ba8c5b01560c540b7817518b631b4288835306e60c12240d0fd1042037441090fd117a120444d85510ae104f61238dcf027a1604139413d827a13fa1a1cf5d06863d6a07fc03d01fd04f61238243050e000c2088dcf035214f42478d3720c611042d483650a9e17e42d7813d028a063c43b88f50a7e167417181ff11ca15cc3a186f90e2a16344678c55128a27541708a908b3b23d409488e509cb2adc272413d8ba61d7437c859d02520b8c0ff85db087a04f22edc5370a7e26144c58c55131d16762ce85d7827a15c62e987630c2e10f42b885cb04160e8c43645cb8dfa22f42f085e3122d167629b853f130a262c2f2898e8a7b05bc0ba8759062a106225cc2730972167429e45c195ce1f1a2aec52111650f463c583d1083114be2f085e30ffd146677f852f1541143e2998a8489af06b476e42758c3609d21d0c3a112e5112613585190eae135c34d855c855309ac3e382a90a1e28820abc2c702ad10ee230844916de10ec2cf896686430c8454f45bf8bc2178c4f545279b9e149a261c9811c86130a27ecf2d11210aa6154877909fa18ba10acd0f04290e761ce825e8b6339e43c54585870a233c4728f2111b50e864ae83a1132116062ce864a8af3223446788a10f2623921cec39d150d157644688cf09be2282060ca8f150e2a7c0608a948aaf178c2ef8a2281873df44cf80c30ede26421a0c38506811556163828a8a971e2c294c35b08310e3e1c78a488a430a9c450450f8a1e14665f08876884b2a545478a87107a)) (q (ReplayFast.packedGroup 6 0xab4701816a826b16cc2e9875b0dde1a6c3b18617063e234406283b307ca1154715824d0a9e0ab42b9845f04a628540cc8fbc823f237446981cb1191041642a885110ba072c42940f58b8a12542a285690a46423407a810e81b3325c2a280d881eb0d4c27340dd88e6141a063c26b083e381a035c01900d6031c2788002818f01ac00c82c70d4101ae06e806b0aae051400c8f7101ea031c164800309da04d44758f6b10be21dc168848902ce09fa07fc3af02262b3207ac61b018f0064249854f01ba217c44688f5114222cc43b82af0ce23efc7c9406b80321714063806a81bb006407a80bd000613c400c80dd01ea02f400184ed0b8a03fc09a81050a9e1b5a082c13f020a055408f85b3138e244c4e2895713963f4c22181a702b5047e2e9875d023e21847a688d6823f047c4304155935a07144d541058b6a04fc2e9875d0eb61bbc08285b502aa062422188d71e9a21aa0c4c11f0f5e199443541558e6216d42d5815511ae12247a68fff05fe10744c44155823e21b2082d0e70b6a43f44c9810502ce224c3f0886d1f3a258a09fc9930c9d04d62a68d8881ff212400c80dd01ea02f400184ed13261bf4461849d1bf903d600c80dd0b8a01ae24a856900d603d400185ff08ce03fc1bf40f5892e006206ec0c701b3186c05e40c78ad23ec430d82c680d7150c36f851709da349201ecc611e8e3f2a00cc03d003201c403580c70a92036410c80ab11d6153c42f888d11e603d447740d98032031c746844b00d601c40f488ea81af064c771834880d70064038803d017a208430d8195018e15240f6821906e60364055854f01ae037403581351112095458941358ba61d8c3958255086e23b207ac48920aa1a4a035c821110a088c2e9875b0d3601aa06ec8570ba61d8c12a885a81af2264425887901ae31843b1875b04aa1bbc5068a051f3a201a06bca09142a200450982591405031e00c84ff00e304d4063817300e20a1c52e40ab8156000a035c8e711920dd43df404d8622141201ec019007a013400180d709fd00f601e822b0032151403581e50b6101ae01e822100320134035818f114223ac0dd888c80d700640268545192e14240e0806b01ba04fc07a8155031103d641080f5109104fe0c481551095037606e813f1105037641080dd120d00f600c85451b1200f209ec009048205b4260403d803201342a28c97027a063c01e88eb1142239444685ad11b6088c46788ef0f8e0ecc24386991f3907a6450888d031e088c0ddc8db10be22cc46788ef076609d485b413d803201342a28c9700d604f416480030bea035c0dd81d391062204445887f03970e8c3a041bb8882208464b81bb0396174c3b1875b0eca185c34d86ef0e260524111907d03a6079c7ce88cd119605ac26a8a271ddd079e3e2877d03d1074e11187bb11aa0dd44624149829222520e5c5d30eb61bbc42981bd8f5a3e7442841bb9042174c3ae875b0e361a6c0dd82230f7a423c1b588c683773c240b183d5048d04f62a28c97038204f44418189846a22042f084430dfe22f209ec8210a1204f40aac821027e174c3ae85ab02aa178c1118189088606ec45288ad07663f3a0ddc5e3054e2c120c4c8a70d1a23520aac13f112a20842e9875b0dde05264498f9d0f6504fe41085ab0ba61d743ad869b112e04fc0a48a41146e121c4b64149a16e237a09fca3b216e2a3209ec0dd109603d642984430bc6174c3ad87670d361afc42682a7055e0a3c82b82cd1ff2052434840dd8b56250448c8939129232c42f083b3078101ae00c804d0a8a325c035888481af1594055c3ab0dc501ae2ec875b0dde237446988c91f3a1efa026c0c702e601c414380ab048100f601e89cf0b6e278a01ec5b90b762a2200cc04d0456037409f81bd003200f407a80030b4e1684836822d0842112c6c488b501ae2cec2a6823b007608747f88085162e23fc285806a81bb00f409e80dd003212aa01ec13d009a169c2d0906d003203d4410803d027e000c11685a10b4e10842258d89116a2cec33b854d04760d9410e8ff1010a2c5c2c5413f81ea000c00c804d01ff08ac2d0842108960794198403d807a006437d8821027a190c2e9875b0dde193c320867e807b04f40268525003200f42e580ff0312059c2ec875b0dde19fa09ec61b01eb006406e80bd11d622cc42f8877068608240b381d31141037602680190a4a13fa058c41101dd01660228c06803300640aa80590376000c27b88f3027a217a00cc1bb009a000c27b822d04560c4400c823d00b205544ce878b0161016600c804d047208f40dd80f513f2062c1168c6d000613dc2d285430a4e418c2fa836506da153c220805906c603742ce85c081bb20842eb86ab0bb5016609f82e5010e2b9c3e3852f0f8a1ebc3d982510f8100660aa804d045a06ec001822b0622169425d852b055206f427b85a700b241dc11d803b07fa0d4c146830506ca006442f800309460b0c15985f08033208406e860d00321b4c4118d951ec1037619b88c301ba208c6ca8858837701340aa81bb03960b842a3822d1b1213dc1b98c6d06360ce40f341cb809a14942d28543037608b4115852720e61414636836d02aa05d411e823904d61d640a080d706c6110457387c70a5e087c4108e0705ae14fc0e541bb82aa013415485a503760b8605e885f027a0d0a154c22d0456) (ReplayFast.packedGroup 6 0x14440018315097617cc250804d133a104401d80ad058225846d08ffd211a069419e828905c604a431c8085011a15ac0dc828b08723bcc0a185af06a6115460280150946051416c80bf069a300c2f4805317e20ba418686c30d960c9c19281550e661cdc329871301ca14cc77782de82ab122c02a851305be2d8a05fcf5d026a195c38b847111c900562ec875d0eca1cc430c810f027e0394075805317e204d460185e905d20c3436386c30d921b2c193832507be031405f887d044a005478f8e8b0f4504d60888134827f00f478f85910da6208c02a82ea807b20dc41a8839007a1fd209ac0eb033630346088377182504460cc819f16422c7c1bb8b22821f127478f8854809b004c3c080b9045202f4647809b058225846b0804d09fd03761d187dc817b004c11480dd017a3fec07d844d0d4e0a9464a8111078a0f0c800851f035502f608780dd08963a3409a816d017a004c14386b30013002427f410f8026037405e81350036043c114800b08423b3c15085fb1b1210a473d854c821f056c2a0801301ba02f409a8cb504520edc09f84fe817b004c11480dd026a05cc0878c9301fa31b46d080bd02aa056c2a3815682b7362406e415782e6087c2259033047e1f1c459814105a61dac1c28bde82ab04d406e84b5052d043e1fc80dc809b0c8c23e8161021e013209fc4950ad231fc78a40dd81ba02dc09f41478bf2390a087c48f0a8617142b484ed021d03e629c843c81d3250c49e8d8b12990376009813f01ba03e40748009845200240598978827f179c009411f87623a1206ec0f9002608a408f80cb01ba05a409acfdd0025037600984e901ba3f7208fc0f90b8a004c3c0813509d2159c08f8403192104d600980dd023e0544767813f026a141a09fc2290e3e3d9a09ac5c50ad20d4c0a340dd80261714114848d02de16a409a84ed01b904d66318f66823f08a438f82a481f3004c14386b301f204ac0098229050e31f435980cb00823b3c2a384f7098903e6009828718fa03e40b984fe820b06a42d440f980260a1c63e82290d66032c0a880411d9e0df42a18e68816331dc6ae400f889a03e4007401380260414226811f026a2804058813f0005052674684fe827f02dc1dc8317061e05940114135802604142a28e66823f0414009811f026a11945aa813e826b047c09a8105002607ec31785c5016e10841e841458be2210a08fc013020a05142c7813f023e02dc2a5414589fe04d60098135023e044a09fc5c7200e119427e411f820a004c2308135023e000a09ac21b0025047e1d48e22820b02c4001813509e2041400980b1023e04d400180b70812114c6ad813f0a9a0d6c1dc413f88ce2d5209ac11f002602dc2298d5b09fe152422881831c35047e0588013020a044e00180b71432114c204853c820b186c05840ff943202d440a82390c2903d629890708163004c14380b101b33a7c0fd40b180260a1c45b80b50a0d02960fd84d115e500662a08de48027004c00c80a508ca38b421340a58026006405286a100d60b1a052c01900d600641438013014a02f42ae858d016223ac2d6853b1142236c42f88ef111a22cc85b869f166902c673184ad099902962e381568027004c00c806b8812000a009c013014a125c05e88f4802702c44598019014a02c40098407092e01ac2d688ea80d715742ab853710be083c7ae87150e8615dc2048112802701ac058801301b202942468019099a070c49480ff041625ca009c0f501620364052848d003201ac0828173099a004a082c20f01ff087c7ae8aa30aae157427680fe81eb02c442f40d9892e0292058c0a5092e02f2052c01908121412035c4070033006403580a50d42159c05582c6814b041405880d900d6006403880f50896047c290855d014a17d40b181df05a223ac45088cf111a1f1c06281351d0a04a438c82e30d360af208fc0d900d601c400c80f50a32155c08280b1023e0b2405281631eba15c416841359d0a1c8430c80e5015a152a08fc0d901623d7400c85c500d60364058810501ea047c22583b711e63f043968163060e386c3c5867701720d9414384191d9236fc120854f20320cbc1a38600823f01c41c7410581620364035801901ea0414290811e820b036400c806b01ea02c4082411f85a223d446d836911ca19d4467410580e223ac2d68519031e3dac3ab86f711b623944678457048502c600c80b1076e07540bd40b181b202c430d855c81630364035811f003204140388aa3016223aa08fc44511b502c600c806b020a01c42ab85ad0e9e1c7447984891c3a02c206ec56901ba11f478b41058b8a12542a2856916aa1b7414b8fb108620eb206cc06b003201c406c80f5017a04140528163023e21f42da84c8823f03d4082816308960edc76c80d90b02058c07a85c5023e04d4444863f10fd04d60b185b518d2371c24283070b5208f41dc411f9132237444288c90f7e0e8c2da8223018a32640e68dea814b36242e283d1014a130a082c0f5017a3b6406c8105088221f47ad88d70b6a12246e28c69060e058c70d85f50b8a0ee405c8ec920a2029611d82170149041608289130ba61d6c37781d311c61f1446c8f9d1199041608285c5023e074c63081350ec61d9430b87131696231a09ac5b30ba61d94389875b0dde1a6c3b18617017a0b242e281350292088c83e81e708be)))) (q (q (ReplayFast.packedGroup 6 0x5e009800900a6006c2e4803b0b462b740058163002a414c11383b7079210442c9803704ba03bc2838e2d08f60bc400b87ad0f661ebc3e187bf049e1ed2029c2ef0025002e01d8009044e0f1c00587890291002e01d8053078e0edc009800920a614f4005804d84d60132005c03b0026014c1db83c70a7a002a029c01308220bbc281403d9326087c0a080531eba23ac3e388b311ea16b41a0803c80a7264c063849d10463d6c6f782b4809b1bec02688eb0f8e16b47ae90fd0b0a22ca026d0fd0df6084c87e86fb093e381c24e81671eb500f64b98385018500ee00485c9044e00ec6598caf04c200f201dc04d0012089c00980590f160f6c220803b1bee1b6201dc0090b92058c829803b044e16a4242801509fe018464f8053008e0ab403540478b92011c13e406ba1fa01ac07a827f137e0302035d0fd1c0e270c71b853b120a28f42f28a3880c3126c1b78d4080b3013429440538bda15747cb8936809b00ec00485c9044e45d417b8059002500f672884e1032100ee00482270b9216a42578246802b002400a8f77058a172401d8d6f0c0500ee0048227002a0b142e48caf04c609f415184e10c0100560048227048e05440df8009044e0054123815102e2316c00a8009044e091c2e485a907c6146c0ee81d90f1213fc5998502802b00242e48227002a0a8c1628f77211609f474e8021892a248430340159b9e004e00490532029002e00485c904e613fa004c009016e00ea004c00b0b8e004c1148009077a11947c28015054a03f411482871df231f435984051ab2158200ac0130016171c00484651f0a0ef401081af04520a1c3598cc7080a35641fe4009802608a40048b430029002601d80210256004c01d8021035e00f41438c7d02e6002201dc0130d66002c035828680670fdc78a40218016171c009822900422d0c152828718fa1acc065809b076e1292010c00b0b8e004c1148021050e323c1608f95050635b2010c22918fa1acc0208151013e3b3c2d484a5091e1a2200ac0cb0bcd002e00980bd0582002c7bc8013045202f400582c11fd63ff402987110b3e000c11480b702261e7485c83171d9d002e00980bd001600540b982291ffa07740ec8e2f05820b8c042802101561af40468c8f000613c4898854f047e17d40ed81630366368407681a503da1c442d783d300661094184811f108500ce2e987630e560c241df82550fb6222421b883e804308a47fe81b3192e362432a87110b8a15aa00ac00b002602f416080151b3a01fc31d4015817a004c005878104523ff40d780710011002e00980bd0452323c7fe801502a2002c020823f1d9e3e2c0dc85431b1218e2005c021002608a405e8ffd002a0b046488053030e023c0438f3b02a2323c6d080ed0006002c2a183151b12119c0198a9d0612211441888291076437c386400b82ee002c38f4033802602f416082291ffa00540108c9100a6061c2ec87650e261d6c37787630c2e19f44b08821011e021c0ff8f3b02c6323c6d080ed00060b242a183150a7a362422084671f6a0d4c54e854f180a00ec01981a300c2079c026406181c60f62029c61b0179008600980bd05820084171404d907203e43f54021802602f400a80210452323c7fe804d08ce10b4005853d1d9d013600980bd002a021401082c104523ff40a881b9030e02340948f3b191e36840768f850c0a2a7405d85af0a9e10a42fa844107a600ec184884509ca20ea01dc5d90ec61d6c3b286170dde1c4c019803b009a014c07c87eb0f1e1f9a029c8390f1e209a026c04d00a61e3c23b83a31309014e4ac8b471305013607c804d0f1e2332026c9d7168e2a0a01dc03b105e03e43f4403b807605ac53f8b4713a500ee4e88b4714f900ce074803310aa06f4424403382d62502010c2c1045211fc23d85f50176075a00ac0bd002a0874009878107ae02f400a8033007a10cc1608229000610440c3856d007602b44b08c8f1b423ff484681a505c604a4042808d03723bcc0108ddf08520cec2d784550bee014c16c8061017e059c2f488f31d0a1c6439087250c321c4c6c2804d10760ddc23a404d809a096c5b440bf873a20f2030c95d130e2d1c3f84053980a1bec2e9875d0eca1c6c30c810f00c2014c5cd8bf917fa30045ff8beb03fa048c25f8e0080a704d402981670f5d018608885e9009a0184029cf5b1e3e20ca026c0eb033a2fcc1bb8bf4807b08a40d68c8e806713dc0014015802602f43c082c1009a00542a68d8909ad0056026899d00261e0405c8229017a000c208803b191e026c0568c7d058225846d08ffd211a069419e82c90942144418a84bb0be600540ff82db010e023c16a856b051610e42d78ef306a6115401984a3028a0b6401e86510e1e014c07280e70202066c0a18bad06ee2eaa029c2df1dde143a01ec73102aa23ba019cc050bb21d743b187650e62185c30c871300a600cc1a680bf020200f422381e6820303845d08ba306ee2e7a05fcbd117aa0ddc5e94033980a02fc0ab8101027e00cc174830d0d9218a402d88f8827f099485a819b0c462db46118c27185204648c54101820204fc598819b1849055e0ab88f901c2097a0abc265028703840cd8ba8827f0ddc3bb41019856066c59b40bf827e03ac0cd8bd917b60ddc5ee40538202217442c855110b500560098229017a323c3c0809b0172) (q (ReplayFast.packedGroup 6 0x15f41b0856101fa0b9c102860e8063022458e808316d6009c0468bd7028a00c460f80931c2e033402d814986ae038c1f78154819b024c60c83970062307c0478c0b03e2022458e804901062dac031808d17ae187c0a486c1022a2f2a049c031183e051460b808316d60fb41a78d2500830dec60d4031828a023c60581f10a9e022458e804901062dac0138063011a2f5c1cc811b1dfa18d436086cf0c4618b433183610216385c0ab89fd00622e1c6618209026100c60468bd70236020c5b5806301122c741cc808f181607c40a280491dfa188c1b0854f0d9e042c70b8157006201040a88ba702b20f741f483f11d5e31dc04980cd004505666a8833905fa08f463f4157811202341ab815187e634ea085cb1d17ae42741ab80e3170e2d441ee83f3021630620a4c6210c5a187c0a28c17011e302c0f88089163a01240418b6b00c602345eb814922aa1b0460a8117174e0dec60d84351976342414e8c0882930e5c1c98c191c82306a0a2c14518320e5c0478c0b03e2022458e804901062dac0318359029218d43168151006105565a88b8682a3011425b831d00360704661814f87ae2e1a018c063163a012431a862d181600c45f64149811a2f5c08d8115022e307c5e59141174d05160478c0b03e2022458e808316d6009c031808d17ae0d2c179909f190a0f7477883f307d2307c5d383570732046c4fe8eaf162e024c63b8dae82872c7460e81e1068a352460b413f97ae2c741ab80e3198e2e1a023c0090b7a15a415c8601008e0b1a09acf4f1dcd04ae2798002823f28843e24113855a180c30084550a9e32a416585748223105400140f9881e000a05ec5bd016610ac28080f9159e02f412e90e102ba06da087c413075d042e69e832b188a12fc60b41038a723eaa07ec0fd001104067e180b30f2d03f646085bd01fe03ba07dc281016503e62a290d5211a165a07bc4eb01dd011e14084950b9a32bc0d8804706a2010418940f59506083c49c40ed81aa389c06940eb8b7a0852074c4150165039e1558f5481cb12a400440d185021b92065c29b1b61032632386cb07c20e548798ea8818f031c3f1820f04121fba063c20b0412204a061c0c513ad03060ef821e817f09bc05d40bd9c0a349456740bb858e328a05cc1ed084102ce00187728163240c0628922815b30641ca8c1e804332bc020816f00420ca2055c7dd0f9208343e7409f844e170c65780b300d6352a04dc56b1e7900862d184910b9e08c40108022812b14e46f38faa803b170c00e8191046501de31985390a5a23ea026c5cd009901c62d6857a80d71d1c814406187d634e202cc22f057e01dc79c40538616138c3a4404d9e82026481440478a8a18246bd403d852a002201dc5cd098d00ce114815901f606d40e4402181a209e200ac4470f35004e0f782cb0421002e2e880098012089c005801500263ddc7ba80f7004203240d7897880430b140fb8f6880270084009817102e6002400585c9044e02dc22983b905ee359a010c0090016172411380210f3a03fc21040218012089c2e4800b016e114c3ce80ff0306114200ac0090016089c00a82c51eee3dd407b8de1008d005600a80b70015005600580130066008400a8e9f030500560058453004200240058013006617247468014806713fc010c00b0012172407f401588421142009c00b0012089c3ce400b802600247bb800b044e008404d80951eea3ddc16285c9044e378400a827c80430024009800b0f023dd411385c91eee0b14019827d1bc200840a881b902e23f7c0268f0c80673ddc00acf1108ca3cba009c053007604ac004800b002a00cc01d803d0f3e004a026c4db1ca100ee0198009044e002c00a8caf04c21724300860307ce1382019c00b0012089c00a8013009a38b4019823f07de3d02019c0130066002c00a804d1c5a0024232817102da089c7ef803a809b002c009803302e60132019c0130016002411380151fbe1724085826b00a6118c71685671b9e1194019903121fa168c2468d2d0306010402285a307b61bec22089fb1c0e21dc42f87c711ca3cfc4594053802a002c00482270c8a01362048506806700cc81140138012002c00a82271c5212647ef83fd002500f61138644802b002c01e80090016005405c80b3044e1444714403b804600ec35c40158016002411380150f1200f620485028077040c36d401580160ed42138009044e38a42e4801502061b6c009803b00360f34058403b8b32002200ac01309fe002c0048227095e38a2005c0090b92089c005801505460b147bb8483211609f400bc18d07f900560058009002a005c11f80410b92089c059902900761d1c0a784c31c5a119c22784e91689005e0048015044e00f43508cd50012005401e82270016172405c80b31d92005a01ec0090b92002c00a82270076016401e84c30e5e014c02640599d1a15240f183cf22f5014e00482270b9202e40598e09079e14442d4403d802a325c2a38320807702e405985411ac20cd200ac009001602e40598227079625d427f8009044e172400583cb0b5202e405985108017002400a8f750015005e2b38f1509e20972005c03b078e0f241dc800b002e1064278803b002e0edc00a800b00b2014c004905304d600f202ccb5508623812029c03b002e0f1c29e8012802f002400b82270f1200ec1e384110525) (ReplayFast.packedGroup 6 0xada012c023183a307c2358bd700fe2dac0428b1d004e022c6058043004a306c1d18381007e305c61082f503e200e47358d69162d00e660e8381182e302c0e081cf038e2fb460480451da100960118c1d08d62f5c03f810e8003008c60e8c1f004a30640008b6b00722f5c0568007800e00fe0458c0b010a018c0278023183a0e2c1c0803f1c6a305c60482f51ca607ac1b8850900821a0c66d86870c4618d4723801f02422e9c0228bcb014203b2020c2f51b4e35a45f64039800e018c0278023183a0e2c08d808319d218d40068cdb163a0de41c080871836305c605803906be0102041c007004630740158b1d010e302c0f58c09015a008c60e803f87023b0c17a8c168057046c0118c1d0716003438283790702306c01f8c16801b01440948043004630743678623213a0d5c071813f170e02645a883dd0b9e0fac59e82e70ac2352a003c023183a02b461080071816021c58e808b17ae013c0218023183a0034015866f0dd21b9c3118701213a11741ab80e307ba0552015c0071816022c5eb811b010e2c740118c1d071615641c08c1700561c1401fc45b0836394a015c0430d9e188c3ba866d213a0f745d380e302a9003658e8bd70236018c0118c1d0716010c4fa8ce90c3e1b3c84e80e3170e0f5c085400780c6013c0118c1d0716010c0ff81f10ade143463a86e90dce2f5c31186c1000e099c042801f024a30545e58093174e306c050838101a6422c60b8271218a31dc8394001804a30640278c1f0086008c60e808100fe302c5eb8001183601a40068c2103e215bc63a400d9836008c60e8c1f06ee305c60d806900fe2f5c08d8081181601f458e804f00463074021800d181207ac3b48c75097a15b42b58d3706b603ba006c03f183601fc5eb8081181601f458e8023183a003400f81db1da1007e58e8b1700562fb2006c2ed00d2013c0118c1d0716010c30f86290d9645543768d0d064a30541d384bd07ba0f842b6856b174e17e428d8adc800301fc5eb811b0102302c0278023183a0e2c0218001074e14342b68c21010630240f58755001a1b3c00f40839d860c046bf400d8102302c027800d05d218d460b8cdb007e0d6c020401f8086008c60e808118161434610838b1c6a0e9c2b6807f17ae046c03e8b1d064a1cf41ee83e1097a2e9c6bf8c090cc21c1c22d841b20560dbc2d4801f0b92036a000c07f17ae01f458e804f004630741c580430dd21b9c367808313ea0004133800d06ae2f2c192814387ba422a041c081181607bc0f881eb182a3084604851d028e0dc2012c0250106306c17d814316d602040a24143983e00940418c1b05f6050c58e8087028b051460541438106306c03a80430296302c0458bd702862e1c0718a6082970bec0a2c1f103d630847618c088287020c60d8075004630741c581430c3e1c048558c8882870144021909d06ae0fcc5a8410f86f22daa041c023183a0de41bb8b6b182e020460581f1028500960118c1d183e010c0258b6b00fa020403f8c0b010614340128c211836052c7084083963a01245eb8023183a0e2c02186e70002099c0a283568003012437486e70c4627d4000805a804b32240218023183a143461084cf1c6a0094844404b8046307460f838b00c6020c5d3804b024a18f4384838106f2305c60d8c89083611641ee8d308107008c60e8c1f0716020c5eb808501162c746058049021e099c0a2cefb1795050e0a58c20821f010c0118c1d0dce14341c080cf9842052c60b409380460de460e408381060f7404940ad86f2306a049c023183a0e046988c168107307c08d8063004630741c580931fb2106c1bc80828127010c0248b1d06aa0fcc3ca40839912306a021c043067a008c60e80830296133c0a187a100fa24b2041c0430106024c60b8d4909a617fa049c023183a0d1458e808f80fa39b2041c023183a010c19e8ef11dbe305c030c3771835010e19e8023183a078460c833f2076305a020c2f51d860dc418e8c090a1212dc6d38bec806300e41bc8c1b05ea053c18e8ea7096e2fb2011c08f010602246058b6b163a009c0188c210046010c850805b17da0cf42be80411c2e12dc0878506808300c46108089163a020c5b580230086009c02d833d02960102021c023006230840448b1d011a2f5c0418b6b011e302c1cd8043067a01840568b8701260f5c020cc17099e1e8402040cd82963062021c043019a306a021c39b011e302c0418b6b011a2f5c0448b1d006230840118061015a2e1c8c08042819b02345eb8031184201841cd808f1816020c5b58089163a008c0568b8701062dac1bd83d7182d02b631286690c4218b430f8049158a2b1c7538cc3217a04cc0988d0917da07040e88447040630242ad876d019e306a030c11b0232307c02ec5fd1829010e60c86250cd2008c0188c2101122c74024808d17ae020c5b5808f1816010c05685fd1a3a3052021c61f0d96188c03191550eaa3054604804307ba17f460f80c916a22e9a021c32520ce0b9c7618c1a804700c46108089163a01240418b6b004e018c0468bd7011e302c1ab80e3027e2e1c5a8809907ba0fcc1f783eb07ea30640568c1f0236033402e861f0c461b2c8aa87551a7a0c9460a8c09182e0b9c030815f0086008a066c089163a02345eb835701c62e1c5a883f301270f5c70b405d80920224047805d162e))) (q (q (ReplayFast.packedGroup 6 0x302c0248027000e009460c802900562e9c01790ad17960274016806d182a0eec315402f804e0124031865d0cbe188c318807b0c9a0804036402d8116302c0428b1d0002010c084809d020e1d4c06f8b868057028c72d4029800a009460c8c1f00020484092812717962e9c60a826d1b45001e00f8bd700322dac0028c1f005201d402580931832001c60d4029804630740218005183e0e2c00c8b6b003e2f5c0428b1d0116302c0148381182e000422c83dd005601145d34029804e1c1438187070c4618b4375864d00da082c1d3401f80322dac0118c1d000a307c1c58001025211ac08d8029182a007c5d38381182e00ac22c87050e121924335902f02662e1c01883568057001460f83dd07c234c460c4029800a307c08d8023183a11ac094801916d600040148133139a0b2c6058087163a0d5c05180d507e600ac60c4029800a307c08d8023183a11ac1c586630e02116a00cc023183a001460f838b000201f4040807f163a302c5eb804908d6046c00c801f182a0b2c0f789cd0cc61c04133845902862f2a00fc0a3105500660118c1d000a307c03f8bd708d60204605807d163a010c5d3835704ee199c331866b0c460324376904b1832143406740058002010c0118c1d00ba00fc5eb801f000a305c0148b1d0082412c016861f0c4a1964334802f17960e04675813316d611a404084671816106c16580f1182a025c00c402f800a305c011802f000230740538eb100c1013e062887a805f001460b8023183a023c0178bcb000a305c000805d007e2f5c00f80430046307458e8041209600b41c0861f0c4a33ac5b586590cd202040998c0b08d20b2c2338c150836062c0788097174d00be0028c170002017401f8bd7003e16942d085a70086008c60e8029163a0104024904b0702188c5b58081014201bc605829f1c82302460d83870ea900a607680058002017401f8bd7003e010c0118c1d000a2c74043807d18162dac0318ef106ba30640278389005200c45c3810d005e0274036862b015a1b040418c1480630d7401a4029807e2f5c0028b1d00fa2dac1ae808718160174000804300463074014818b02122e9c5e580e3197e00c2014cc0b17ae305416e8d14803f046408b8c150033062c5d3400d80161f7a002c03f17ae03345d3811700a201040248001004630747788c19071200340408c0b003e188c3aa8c0902ba0064034806518362f2c05380048033014401f8bd71de230640068081181601240668ba7022e008c60e83890082007c31180190131007e02880010086008c60e805b003e00a4048401980a200fc5eb8ef1183200340408c0b004630741c480490086455430f8019003d0336000805d008b028c11380da8083010401fc05d000216942d08085163a00fc60b804515ba034c5d34045807e305c0458c0b00fe2dac0428b1d0086008c60e837918360bd43a980010382073c0e38bed1812054c0228237036d00fe03f803e813b00042d285a10b4e07040e3809c80bb008c60e83dd00ba305c06680f3163a413430f86cb0cb6042a066c0f30199042e1f68c1881e70174076cc1700fa00fe01f8b6a819b0fbc02e8c17004630741ab807f1cd901760118c1d00ba0e341c480cd1841027614f8c0880bb0f740008023183a01741f683ef18322e9c07180ed163a3984641809c81db038c60c8043010e02146058bd7022e1e14041c1f10105038e6998b1d01a7037c0a7409d823a36cc5e54091847a2e1a02ecc1500ba2f5c0458c0b03de02445b58085163a009c024806307ba000402183ed07de30645d381230f0a18f431b80df0daa2c5c5c3906702a602748398c1a80bb01746998b1c80bb008c02e8c1c8123008c60e807d00fe2c745eb805d87da038c60c400180ba2dac0008c17007f008c1c08c1c800334cc000401986b612dc0774001800200fc60c805d001a2f5c0458b6b004630741bc83811836305c17a80190c4635a400f4019800201745b58023183a0de460d8381182e420401f8c19001a2f5c0458c0b00861ba404883a300320d6c07e409180ba2dac0118c1d00020de460d8431008614346108e3504d100365b58b1d004630740218129001a038c04880410cba199c0ff909d0c3e0e0460b80d30ce60de45e5814d1835034e0318023183a0e240278ac508d211b4233841b06f20e0c60d84351796045409880f30d820ac4865405d807e0004021807d00fe2c7402080a1182e017402d8029029d01760118c1d000200fc60c807d00fe01040508c170712010c30f86270c521a5c376805d01a60e9a071c3dd07de09ec5d340d380fe2f5c0408c0b00fa008c60e8389009e010c1ad80fd015a30542fe8c2101a6306c2af84b7001613d481340d383e2013c6c0812d1b4a03bc25b8b1680bb000401f807d00fe01040508c1717ae02046058023183a30641c4804f008615bc610835b00ba02b615682cb22aa0b743c840a180fe2f5c0408c0b00fa2c740118c1d18320e240278043005a303c02d84bd0c3e18a431186ed014215b42b78c210bfa15ac60a811903ea0ddc604851d183502860118c1d0d96196c1ee807f17ae02046058389009e010c1bb83a7183611a42cd8bcb00ca04548aa80999c9e3054041c5fd184101065eb8149163900fe00083ed06a60ffc19c40018002009460c8353007205f419c89b118fd00e61a983f107d2) (ReplayFast.packedGroup 6 0x440bc80268023003416482a7055e137c34e869f0e361aec00890f1059d009601089490592005400580090502089c01e802709d6178c15389470b5a14d47e1803b21e2328c156849d0ef1008600a8009097a0094483828100862d9c0108d4a804b092c25e82c9002a00242de8855004a03fc28040158012105400a80fb0011005600484fb0aa6036400a4023801203ac66386b2803f00ac0c24015801213bc0028049032a104c00485bd09f613d400a801f00be008c1e983c907ae03ac0a08e8d15ce00347c38b16802b00541cd8009008207cc00484ef09f6102c19c40238afe02ea00ac015001215f479e84ef0b7a008c113804307ce0fbc13c402b800206745944023801213bc0ca80150112161c011800d162e00242be8f3d09ea16f420580b905e1008e004857d1e7a343c2778195011216f402f808d08f213ec6cf858709ea0104573803f08160bc405c8b1721e2012a00ac00909de13ec02080150046367c01680ae8047005400484ef09f601040118227015e00ac016c03503e5008e004801509de13ec0208023045200ac2a981f2805700e419c40238012017c5ab401f84520c0c79b401587ae02ba009c003016e00d40a08b0a800f001c0118026800f1ecc004800709ea200c27d800f00562014029802c800f00ac01880091012001c00987e10066005407c87f8802b14e416489b7041a0054297844d0d521ab41de801f08ca095c3d087388067001c20780088027004c09d8806800f1ff4003800f00562014009880700a6200c2a18d5a805700240098807082a114c2b484eb0f4a3f0c20580bc802700ac0098804806300242de85ad006100b620587fc8057002401584eb100500ae01588090912002420a800f13ca38742a787211e7a1c4c22a82ba805713bc0044013801200143fe80131006014c20a800e802700ac3ff80050ffa115c1d9801308462022015c4bd0a120024226802d0ffa007c23282ad01363a3420787e109ba04e427a800d0ff200ac401402d801216f4016803181fe200a016c053000e003a015c1351f2500763fa84f509f213ac41c8835001a16e40c08003101e083c0d086790d361c2c82b8fcb004e20dc2de8229091e0412007c009001e00b407e400f8012000c00787e5003a1fcc01780ee803b00ac40e801d0ff603bc0b989e8803b2034006820f00562074153873b008e206a007c80d001a083c15580310ff600743f9873b001d00762b6802b103a170c140822701ee140424785a9003a089c14085c306a231bc0354031806200f43f940318ada070410f880d0056207401884410f5603ba018c0310a9e03dc1258539001a083c03c881b0302328c0ca82ad1582039a018c24b05560034107802b103a01e407784eb0a86206c23e85f5030211045608094805701543f98033001a00ac07e80310fca002408187450e523f2c007c00f01dd015602a8033806603ba02ac00901de003c01887e5001a00ac07e81030e9a1afc3a18731001207e402a87fb034a01640bf880c8063000c0184033805603f40048551001d00c6077802b01fa0034406820f0a5a0024275881b0aa215cc3a287291f961fcc017c17306a100ae077801389ea0022007c4eb10350036004805b00120144018800d0fae017400585350b5a004c00787db0bbe111c3a7871d00221eb2009c00905221eb2007c00900ca003c030841701f5003e02e8065005600242de800b0f9e00343eb85350f5a16b43ea844701ba018c14087cb219a1f3400985e10fa6003c7e3823f0065004e223800b0f9e00343eb8535006216b4038802f0025019609d87ac80c702943d6406183f61eb202ec00908261f54030844700ba13bc3ec40618f5a17842ef87d30b1e1f6a02fc4fb0005017600687d7006210bc20a803680b7104c3ea4051800e03ea018c00700061f3c15387ad0f9a0404004400d801a105401887ac809705041eb8284809313bc021c281013d002e42e804b0092249c021890d00162544011894d0816040449e891f0f261f72025c00b082a2542024c00b02222542022c4f900050086010848d0651010e42e800b1f862542020c4fb005900de01b80ee807f3a7c05981fa806f213c004803181f602d2017c743022500b627a80ee802b0e8c00a402b818e02aa00cc0d70031009e0048415004d00a62ee8b24804f002401589190006009c27780288057000c4f6891913ee0a04759880102821adc02b8b0b006e00d40684027804e2462014c009142e27b410780e9100226942058415140627dc062805701d62be40438bb4804f26945098181032a03a40004025882a22aa011c4130011007e2328f008033060400040138f921f3c5f087dc800f1054004400588160022000c001003e00645b5807d004a00645b5807d163a01240408c0b000a307c00f8bd70236008c60e846b000e0e2c00080430052302401381c103b62c5c02f80130c3e18943148c150cd21bb406581370cde2f2c10382668053012408d846b0716019c0f586610eaa31d43348623026e083c02f402780322dac03e8b1d009202046058005183e007c5eb811b00463074235838b000216942d085a702ba06dc14f82991796305403282cb19910096113813e803f01fc5b58019800e008c60e838106f2305c7298c1a800f106c0118c1d000a307c1c58001008600645b58063003e2f5c042808b163a)) (q (ReplayFast.packedGroup 5 0x2341cf8b2c801b04a40978ae7016e013c841400b8006002400284eb09e603bc00a800b074a0034008812b004616f42058021002e04bc00d801d018a24ec00c8914803b00242de8011000a008427589090032240200dcbbb011a43a200cc015001614d42d68003001a00240088005025613ac279802301de0e9400b85e3054e399200bc40b01620a345dd4013804a0022007c00909e633b401a80e4800b00c400485bd01fe006400a80090022065427c80050aa6000c0118013002e05cc0a0823d15ce031c007821f096e0a3479d807303e6007c5b887a104b5005e58b821f1cc60f5c12440138aa608a40a0800b001a00dc87883a515ce08f41eb8e63064609ac03b88c3051a127455c8f0e800b002427c80190022065400a8013043e001419c8017048a00d41eb828d162e07cc01b4017801216f40b78175095e129a009c173048100460048281003a002400a8027044e0a0420580170012089c14085bd002a009c01d80291e7a102c279801101de006c0c1842106660fec0cb82f103e5004667680350dc9000e00a80090022000c00981110502291451f880f124a009c27980ef00ae00a410f896f1f32059c5928ced17ed00a611384830279009e5b38042802700240888009004e06540088012804f0024028801100060c7c0138009025624944d98023000213cc07780570052039463e8035162e2be404582c7080100a600880090256249418f800309e603bc02b89b3004633b457c80c5081628da013c009025600b4012c0bf196a31f200cc0450011004e49289b3148206042ee800080070024275802700121774008800909f2000c49289b300322902008c01500120b2401280130022087c01781731aee0b1c2758ca30ad60f4c1914011802600240088027850200766a58009050213ac11385bd02de12bc0c88fba802300cc0048027032a0b2401280eb0026004400a85bd003a34cc67683230aa900762ee8b1702c605cc00e802b00522ed40708bde8067002416480130b7a03fc0a04027801213ac009c00900a2004a00bc6e50906005c0264013804e40340088031063e002427980ef00ae0b24072803507ae004c594830b137d009e0088031063e002427980ef00ae009401382a7059200540b18ced081600cc0758af900722c9410780c301e900e600a800901823624206403380120b2400a822700763f0c6518141055a2c2c08f820f0ebe19ec0d140318012005470a4025802a0024012802d0d6631f470a84b51cd100b602880088057083c104898e804b00242de803d004308a420a80b30151004601289070042252400a800b001216f42058415127202cc27589470a6a) (ReplayFast.packedGroup 2 0x908260024028800d001600440048005001e13ac27980ef0256000c00a85bd0816008400385e3002e050426c8001023e26fc29a85ad088e11ba000c01300022c2c0cd819d179e00e45ef4017816e0a3403980ae801b002c0088009000a003c27584f301de04ac011800300ae2be4205800d1616))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26665 : (runProg 6 (evenMask 217) (s26665,get4 s26665 0) p26665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h84 h90 h94 h106 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4819 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1183,Z5530,Z1183,Z1183⟩,⟨Z2234,Z7521,Z2234,Z2234⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4958 u14 14),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u90 Z1424 90),Z5794,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u108 Z2498 108),Z3519⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5088 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z6759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R Z2715 u84 84) 116),Z3750⟩,⟨⟨Z926,Z5255,Z926,Z926⟩,⟨(R u38 Z1937 38),(R Z7072 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u116 Z2916 116),(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4847 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,Z5581,Z1235,Z1235⟩,⟨Z2310,(R Z7596 u28 28),Z2310,Z2310⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R Z4977 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5860,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2560,Z3579⟩,⟨⟨(R u7 Z720 7),(R Z5115 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z6812,Z1773,Z1773⟩,(R Z2766 u125 125),Z3782⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5310,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z2042 38),Z7209,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u121 Z2957 121),Z4655⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4896 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5633,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2348,(R Z7742 u28 28),Z2348,Z2348⟩,Z3413⟩,⟨⟨Z499,(R Z4999 u14 14),Z499,Z499⟩,⟨(R u127 Z1583 127),Z6405,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2634 u52 52),Z3620⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5165 u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1822,Z6887,Z1822,Z1822⟩,(R u126 Z2800 126),Z3826⟩,⟨⟨Z1076,Z5451,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z7265,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121),(R (R Z4746 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4922 u14 14),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,Z5683,Z1372,Z1372⟩,(R u127 Z2430 127),Z3449⟩,⟨⟨Z551,(R Z5038 u14 14),Z551,Z551⟩,⟨(R (R Z1655 u94 94) u128 128),Z6726,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2657,Z3675⟩,⟨⟨Z859,Z5223,Z859,Z859⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6907 u28 28),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R Z2851 u63 63),Z3861⟩,⟨⟨(R Z1123 u94 94),Z5500,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,(R Z7444 u28 28),Z2207,Z2207⟩,(R u62 (R u57 Z3130 57) 62),(R Z4770 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4823 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1193,Z5559,Z1193,Z1193⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7568 u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3317⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4962 u14 14),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1447,Z5809,Z1447,Z1447⟩,(R u57 Z2512 57),Z3528⟩,⟨⟨Z680,(R Z5096 u84 84),Z680,Z680⟩,⟨(R u38 Z1713 38),Z6782,(R u38 Z1713 38),(R u38 Z1713 38)⟩,Z2719,Z3756⟩,⟨⟨Z942,Z5285,Z942,Z942⟩,⟨(R u7 Z1984 7),(R Z7132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2928 u128 128),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4874 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5590,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2321,Z7611,Z2321,Z2321⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R Z4984 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),Z6175,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2586 u52 52),Z3594⟩,⟨⟨Z758,(R Z5125 u84 84),Z758,Z758⟩,⟨Z1789,(R Z6840 u28 28),Z1789,Z1789⟩,(R Z2771 u125 125),Z3787⟩,⟨⟨Z1044,Z5426,Z1044,Z1044⟩,⟨(R u72 Z2074 72),Z7219,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4906 u14 14) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5641,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),(R Z7753 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨Z514,(R Z5023 u14 14),Z514,Z514⟩,⟨Z1606,(R Z6493 u28 28),Z1606,Z1606⟩,(R u116 Z2642 116),Z3641⟩,⟨⟨(R u1 Z823 1),(R Z5173 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6891 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u126 Z2813 126),Z3830⟩,⟨⟨Z1081,Z5476,Z1081,Z1081⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7278,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4928 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1377,Z5689,Z1377,Z1377⟩,Z2454,Z3472⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5044 u14 14),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z6740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2693 116),Z3691⟩,⟨⟨Z880,Z5232,Z880,Z880⟩,⟨(R u38 Z1879 38),Z6948,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z2862 127),Z3866⟩,⟨⟨(R Z1128 u94 94),Z5509,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2217 108),(R Z7452 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u62 Z3183 62),(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4834 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u8 8),Z5564,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7582,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3327⟩,⟨⟨(R u72 Z386 72),(R Z4967 u14 14),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1470,Z5830,Z1470,Z1470⟩,(R u121 Z2541 121),Z3546⟩,⟨⟨(R Z703 u94 94),(R Z5102 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,Z6787,Z1741,Z1741⟩,Z2743,Z3760⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5296,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z7178 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57),Z4423⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4881 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),Z5594,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R Z7647 u28 28),Z2332,Z2332⟩,Z3376⟩,⟨⟨(R u90 Z472 90),(R Z4988 u14 14),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1555,Z6299,Z1555,Z1555⟩,Z2596,Z3611⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z5132 u84 84),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1805,Z6856,Z1805,Z1805⟩,(R u62 (R u38 Z2780 38) 62),Z3803⟩,⟨⟨Z1056,Z5431,Z1056,Z1056⟩,⟨Z2083,(R Z7228 u28 28),Z2083,Z2083⟩,(R u57 Z3020 57),(R (R Z4736 u14 14) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4912 u14 14) u84 84),Z141,Z141⟩,⟨Z1359,Z5672,Z1359,Z1359⟩,⟨(R u126 Z2390 126),Z7818,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3433⟩,⟨⟨Z535,(R Z5029 u14 14),Z535,Z535⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6551 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u116 Z2646 116),Z3647⟩,⟨⟨(R u65 Z843 65),(R Z5190 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1850 116),Z6895,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2826,Z3835⟩,⟨⟨Z1090,Z5481,Z1090,Z1090⟩,⟨(R u106 Z2171 106),Z7403,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3071,(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4932 u14 14),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1386,Z5695,Z1386,Z1386⟩,(R (R Z2477 u44 44) u64 64),Z3501⟩,⟨⟨(R Z621 u14 14),(R Z5051 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1675 1),Z6748,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2698 116),Z3718⟩,⟨⟨(R u90 Z907 90),Z5244,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z6987,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,(R (R Z2899 u52 52) u64 64),Z3875⟩,⟨⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2223 108),Z7494,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R u62 Z3194 62) u64 64),(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4843 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,Z5573,Z1223,Z1223⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z7590 u28 28),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3337⟩,⟨⟨(R u65 Z415 65),(R Z4973 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,Z5850,Z1484,Z1484⟩,(R u121 Z2548 121),Z3560⟩,⟨⟨(R u7 Z713 7),(R Z5108 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z6798,Z1754,Z1754⟩,Z2757,Z3775⟩,⟨⟨Z971,Z5304,Z971,Z971⟩,⟨(R u7 Z1997 7),Z7203,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2944 57),Z4483⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4886 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1316 90),Z5619,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2342 u125 125),(R Z7692 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3386⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4995 u14 14),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R Z1577 u63 63),Z6329,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2605,Z3615⟩,⟨⟨(R u72 Z798 72),(R Z5158 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6869,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u62 Z2787 62),Z3809⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5447,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7250 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3033 57),(R (R Z4742 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4916 u14 14) u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1365 u28 28),Z5676,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2423,Z3441⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5033 u14 14),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1640,Z6717,Z1640,Z1640⟩,Z2651,Z3658⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1855 108),Z6903,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2832,Z3854⟩,⟨⟨Z1103,Z5492,Z1103,Z1103⟩,⟨(R u106 Z2180 106),Z7415,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4763 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4952 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z5703,Z1391,Z1391⟩,(R u108 Z2485 108),Z3508⟩,⟨⟨Z632,(R Z5061 u84 84),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z6754 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2706 116),Z3735⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨(R u38 Z1928 38),Z7017,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u116 Z2905 116),Z3879⟩,⟨⟨(R u7 Z1146 7),Z5526,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2228,Z7513,Z2228,Z2228⟩,(R u127 Z3255 127),(R Z4813 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4820 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z5552,Z1184,Z1184⟩,⟨Z2235,Z7547,Z2235,Z2235⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4959 u14 14),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1427,Z5799,Z1427,Z1427⟩,(R Z2504 u128 128),Z3521⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5089 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z6763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R Z2716 u84 84) 116),Z3752⟩,⟨⟨Z935,Z5278,Z935,Z935⟩,⟨(R u38 Z1940 38),Z7074,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u116 Z2917 116),(R Z4111 u14 14)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4869 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1248 57),Z5582,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z7597,Z2316,Z2316⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z4979 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5869,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2581 u52 52),Z3589⟩,⟨⟨(R u7 Z722 7),(R Z5118 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z6813,Z1779,Z1779⟩,(R Z2767 u125 125),Z3783⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5419,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z2044 38),Z7210,(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u121 Z2961 121),Z4659⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4899 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5634,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R Z7743 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3415⟩,⟨⟨Z500,(R Z5000 u14 14),Z500,Z500⟩,⟨(R u127 Z1586 127),Z6407,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2635 u52 52),Z3632⟩,⟨⟨Z811,(R Z5169 u84 84),Z811,Z811⟩,⟨Z1825,Z6888,Z1825,Z1825⟩,(R u126 Z2803 126),Z3827⟩,⟨⟨Z1077,Z5452,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z7266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121),(R (R Z4747 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4923 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z5684,Z1373,Z1373⟩,(R u127 Z2433 127),Z3469⟩,⟨⟨Z557,(R Z5039 u14 14),Z557,Z557⟩,⟨(R (R Z1656 u94 94) u128 128),Z6735,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2658,Z3677⟩,⟨⟨Z864,Z5227,Z864,Z864⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6909,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2852,Z3862⟩,⟨⟨(R Z1124 u94 94),Z5501,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2209,(R Z7445 u28 28),Z2209,Z2209⟩,(R u62 (R u57 Z3131 57) 62),(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4824 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1195,Z5560,Z1195,Z1195⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7578 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3318⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4963 u14 14),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1449,Z5814,Z1449,Z1449⟩,(R u57 Z2518 57),Z3531⟩,⟨⟨Z682,(R Z5097 u84 84),Z682,Z682⟩,⟨(R u38 Z1724 38),(R Z6783 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2735,Z3757⟩,⟨⟨Z943,Z5289,Z943,Z943⟩,⟨(R u7 Z1986 7),Z7146,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2934 57),Z4235⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4876 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5591,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2322,Z7612,Z2322,Z2322⟩,Z3372⟩,⟨⟨Z436,(R Z4985 u14 14),Z436,Z436⟩,⟨(R u62 Z1515 62),(R Z6195 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u116 Z2587 116),Z3595⟩,⟨⟨Z764,(R Z5129 u84 84),Z764,Z764⟩,⟨Z1790,(R Z6841 u28 28),Z1790,Z1790⟩,Z2772,Z3789⟩,⟨⟨Z1046,Z5427,Z1046,Z1046⟩,⟨(R u72 Z2075 72),Z7221,(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R u62 (R u57 Z2966 57) 62),Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4907 u14 14) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z5647,Z1341,Z1341⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7754 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3427⟩,⟨⟨Z515,(R Z5024 u14 14),Z515,Z515⟩,⟨Z1614,(R Z6495 u28 28),Z1614,Z1614⟩,(R u116 Z2643 116),Z3642⟩,⟨⟨(R u1 Z825 1),(R Z5174 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1845,Z6892,Z1845,Z1845⟩,(R u126 Z2816 126),Z3831⟩,⟨⟨Z1082,Z5477,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7322 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u121 Z3058 121),(R (R Z4753 u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4929 u14 14),Z247,Z247⟩,⟨Z1378,Z5691,Z1378,Z1378⟩,Z2463,Z3475⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5045 u14 14),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1668 1),Z6741,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2694 116),Z3692⟩,⟨⟨(R Z885 u26 26),Z5233,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1897,(R Z6961 u28 28),Z1897,Z1897⟩,(R (R Z2874 u87 87) u103 103),Z3868⟩,⟨⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2219 108),Z7490,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u62 Z3191 62),(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4835 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1205 u8 8),Z5567,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7583,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3328⟩,⟨⟨Z387,(R Z4970 u14 14),Z387,Z387⟩,⟨Z1471,Z5839,Z1471,Z1471⟩,(R u121 Z2542 121),Z3547⟩,⟨⟨(R Z704 u94 94),(R Z5103 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u106 Z1746 106),Z6788,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2744,Z3762⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5299,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z7188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57),Z4451⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4883 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),Z5595,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z7651 u28 28),Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4989 u14 14),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1558,Z6307,Z1558,Z1558⟩,(R u116 Z2598 116),Z3612⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5134 u84 84),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6857,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u62 Z2781 62),Z3805⟩,⟨⟨Z1058,Z5436,Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z7233,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57),(R (R Z4737 u14 14) u76 76)⟩⟩,⟨⟨⟨Z155,(R (R Z4913 u14 14) u84 84),Z155,Z155⟩,⟨(R Z1362 u28 28),Z5673,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u126 (R u106 Z2393 106) 126),Z3434⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5030 u14 14),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6635,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u116 Z2647 116),Z3649⟩,⟨⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6896,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2828,Z3837⟩,⟨⟨Z1098,Z5485,Z1098,Z1098⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7405,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4760 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4933 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,Z5699,Z1388,Z1388⟩,(R Z2478 u64 64),Z3503⟩,⟨⟨(R Z623 u14 14),(R Z5052 u14 14),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1689 65),Z6749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2700 116),Z3719⟩,⟨⟨(R u90 Z908 90),Z5245,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z6993 u28 28),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,(R (R Z2900 u52 52) u64 64),Z3876⟩,⟨⟨(R u7 Z1141 7),Z5523,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2224 108),Z7495,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u126 Z3207 126),(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1224 72),Z5575,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2295,(R Z7591 u28 28),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R Z4974 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z5855,Z1485,Z1485⟩,(R u121 Z2550 121),Z3572⟩,⟨⟨(R u7 Z714 7),(R Z5110 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1758 106),Z6801,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2758,Z3776⟩,⟨⟨Z973,Z5305,Z973,Z973⟩,⟨Z2030,Z7204,Z2030,Z2030⟩,(R u57 Z2948 57),Z4495⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4887 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1317 90),Z5625,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2344 u125 125),Z7718,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨Z493,(R Z4996 u14 14),Z493,Z493⟩,⟨(R Z1578 u63 63),Z6331,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2611 u122 122),Z3616⟩,⟨⟨(R u72 Z799 72),(R Z5159 u84 84),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6884,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u62 (R u38 Z2789 38) 62),Z3823⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5448,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7252 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3034 57),(R (R Z4743 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4917 u14 14) u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1366 u28 28),Z5677,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2425 u63 63),Z3443⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5034 u14 14),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1649,Z6718,Z1649,Z1649⟩,Z2652,Z3663⟩,⟨⟨(R u65 Z853 65),Z5219,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6904,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2848,Z3858⟩,⟨⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R (R u106 Z2187 106) u122 122),Z7417,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u116 (R u108 Z3105 108) 116),(R (R Z4764 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4953 u14 14),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1392,Z5705,Z1392,Z1392⟩,(R u108 Z2487 108),Z3510⟩,⟨⟨Z635,(R Z5069 u84 84),Z635,Z635⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2709 116),Z3737⟩,⟨⟨Z919,Z5252,Z919,Z919⟩,⟨(R u38 Z1931 38),(R Z7043 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2907,Z3881⟩,⟨⟨(R u7 Z1148 7),Z5527,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,Z7514,Z2230,Z2230⟩,(R u127 Z3256 127),(R Z4814 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4821 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1189,Z5555,Z1189,Z1189⟩,⟨Z2241,Z7551,Z2241,Z2241⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4960 u14 14),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R u90 Z1433 90),Z5800,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2507,Z3522⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5090 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1706,Z6764,Z1706,Z1706⟩,(R u116 (R Z2717 u84 84) 116),Z3753⟩,⟨⟨Z938,Z5282,Z938,Z938⟩,⟨(R u38 Z1948 38),Z7075,(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2920,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4870 u76 76),Z35,Z35⟩,⟨(R Z1256 u26 26),Z5584,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,Z7605,Z2318,Z2318⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R Z4982 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6029,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2582 u52 52),Z3591⟩,⟨⟨(R u7 Z723 7),(R Z5120 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,(R Z2769 u125 125),Z3784⟩,⟨⟨Z1023,Z5424,Z1023,Z1023⟩,⟨Z2047,Z7215,Z2047,Z2047⟩,(R u121 Z2962 121),Z4675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4901 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5635,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7747 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3417⟩,⟨⟨Z503,(R Z5021 u14 14),Z503,Z503⟩,⟨(R u127 Z1592 127),(R Z6409 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2637 u52 52),Z3633⟩,⟨⟨(R u1 Z814 1),(R Z5170 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6889,Z1831,Z1831⟩,(R u126 Z2807 126),Z3828⟩,⟨⟨Z1078,Z5473,Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z7267,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4748 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4924 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,(R u127 Z2439 127),Z3470⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5040 u14 14),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6737,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2659,Z3679⟩,⟨⟨Z868,Z5228,Z868,Z868⟩,⟨Z1871,Z6911,Z1871,Z1871⟩,(R u127 Z2853 127),Z3863⟩,⟨⟨(R Z1126 u94 94),Z5503,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2212 u44 44),(R Z7446 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 Z3181 62),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4826 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1197,Z5562,Z1197,Z1197⟩,⟨(R u108 Z2274 108),Z7580,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3319⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4964 u14 14),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1461,Z5818,Z1461,Z1461⟩,(R u121 Z2535 121),Z3534⟩,⟨⟨(R Z699 u94 94),(R Z5099 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1736 u42 42),Z6785,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2740,Z3758⟩,⟨⟨Z958,Z5293,Z958,Z958⟩,⟨(R u7 Z1987 7),Z7147,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2935 57),Z4351⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4877 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5592,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2325,(R Z7645 u28 28),Z2325,Z2325⟩,Z3373⟩,⟨⟨Z440,(R Z4986 u14 14),Z440,Z440⟩,⟨Z1553,Z6203,Z1553,Z1553⟩,(R u116 Z2589 116),Z3606⟩,⟨⟨Z768,(R Z5130 u84 84),Z768,Z768⟩,⟨Z1791,(R Z6843 u28 28),Z1791,Z1791⟩,(R u62 Z2774 62),Z3792⟩,⟨⟨Z1049,Z5428,Z1049,Z1049⟩,⟨(R u72 Z2076 72),Z7222,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4733 u14 14) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4908 u14 14) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1352,Z5648,Z1352,Z1352⟩,⟨(R u126 Z2384 126),(R Z7762 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨Z518,(R Z5026 u14 14),Z518,Z518⟩,⟨(R (R Z1628 u28 28) u64 64),Z6513,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u116 Z2644 116),Z3644⟩,⟨⟨(R u1 Z827 1),(R Z5175 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1847 116),Z6893,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2821 u102 102),Z3832⟩,⟨⟨Z1087,Z5478,Z1087,Z1087⟩,⟨(R u106 Z2167 106),(R Z7357 u28 28),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z3059 121),(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4930 u14 14),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1379,Z5693,Z1379,Z1379⟩,Z2469,Z3489⟩,⟨⟨Z599,(R Z5047 u14 14),Z599,Z599⟩,⟨(R u1 Z1672 1),Z6743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2695 116),Z3696⟩,⟨⟨(R u90 Z895 90),Z5235,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1914,Z6965,Z1914,Z1914⟩,Z2878,Z3873⟩,⟨⟨(R u7 Z1135 7),Z5514,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2220 108),(R Z7491 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u62 Z3192 62),(R Z4780 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4840 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1207 u8 8),Z5568,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7588 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R Z4971 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,Z5841,Z1472,Z1472⟩,(R u121 Z2544 121),Z3548⟩,⟨⟨(R u7 Z707 7),(R Z5106 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1752 106),Z6792,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2748,Z3763⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5300,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1995 7),(R Z7192 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57),Z4477⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4884 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z5596,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z7689 u28 28),Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u90 Z483 90),(R Z4993 u14 14),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1559,(R Z6311 u28 28),Z1559,Z1559⟩,(R u116 Z2599 116),Z3613⟩,⟨⟨(R (R Z782 u8 8) u14 14),(R Z5135 u84 84),(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6858,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u62 Z2783 62),Z3806⟩,⟨⟨Z1067,Z5445,Z1067,Z1067⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7238 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3022 57),(R (R Z4738 u14 14) u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z4914 u14 14) u84 84),Z156,Z156⟩,⟨(R Z1363 u28 28),Z5674,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2401,Z3437⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5031 u14 14),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1637,Z6679,Z1637,Z1637⟩,(R u116 Z2648 116),Z3651⟩,⟨⟨(R u65 Z847 65),Z5210,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1853 108),Z6898,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2829,Z3840⟩,⟨⟨Z1100,Z5486,Z1100,Z1100⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7406,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4934 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,Z5700,Z1389,Z1389⟩,(R (R Z2479 u44 44) u64 64),Z3505⟩,⟨⟨Z625,(R Z5054 u14 14),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2703 116),Z3722⟩,⟨⟨(R u90 Z910 90),Z5249,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6995 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R Z2902 u64 64),Z3877⟩,⟨⟨(R u7 Z1143 7),Z5524,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2225 108),Z7496,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4806 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4845 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z1228 72),Z5578,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z2300,(R Z7592 u28 28),Z2300,Z2300⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z4975 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z5857,Z1487,Z1487⟩,(R u121 Z2551 121),Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5111 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u102 102),(R Z6808 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2761,Z3778⟩,⟨⟨Z976,Z5307,Z976,Z976⟩,⟨Z2036,(R Z7205 u28 28),Z2036,Z2036⟩,(R u121 Z2955 121),Z4603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4892 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1322 90),Z5626,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2345 u125 125),(R Z7736 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3390⟩,⟨⟨Z496,(R Z4997 u14 14),Z496,Z496⟩,⟨(R Z1579 u63 63),Z6347,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2613,Z3617⟩,⟨⟨Z800,(R Z5162 u84 84),Z800,Z800⟩,⟨Z1818,Z6885,Z1818,Z1818⟩,(R u62 Z2790 62),Z3824⟩,⟨⟨(R Z1074 u69 69),Z5449,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2121 121),(R Z7254 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4744 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4918 u14 14) u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1369,Z5680,Z1369,Z1369⟩,(R Z2426 u63 63),Z3445⟩,⟨⟨Z547,(R Z5036 u14 14),Z547,Z547⟩,⟨(R Z1653 u94 94),Z6723,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2655,Z3670⟩,⟨⟨(R u65 Z854 65),Z5220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1859 108),Z6905,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2849 u63 63),Z3859⟩,⟨⟨Z1109,Z5496,Z1109,Z1109⟩,⟨Z2189,Z7418,Z2189,Z2189⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4954 u14 14),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1393,Z5789,Z1393,Z1393⟩,(R u108 Z2491 108),Z3512⟩,⟨⟨Z644,(R Z5070 u84 84),Z644,Z644⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2713 116),Z3738⟩,⟨⟨Z921,Z5253,Z921,Z921⟩,⟨(R u38 Z1935 38),Z7045,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u116 Z2910 116),(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5528,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2232,Z7515,Z2232,Z2232⟩,(R u127 Z3257 127),(R Z4817 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4822 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1191,Z5557,Z1191,Z1191⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7560,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4961 u14 14),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5805,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u57 Z2509 57),Z3524⟩,⟨⟨Z679,(R Z5095 u84 84),Z679,Z679⟩,⟨Z1712,Z6781,Z1712,Z1712⟩,(R u116 (R Z2718 u84 84) 116),Z3754⟩,⟨⟨Z940,Z5283,Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z7097 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z2923 116),(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4873 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5589,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2320,Z7607,Z2320,Z2320⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R Z4983 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),Z6031,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2585,Z3593⟩,⟨⟨(R u7 Z725 7),(R Z5124 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z6839 u28 28),Z1788,Z1788⟩,(R Z2770 u125 125),Z3786⟩,⟨⟨Z1032,Z5425,Z1032,Z1032⟩,⟨(R Z2055 u8 8),(R Z7217 u28 28),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u121 Z2963 121),Z4695⟩⟩,⟨⟨⟨Z87,(R (R Z4904 u14 14) u84 84),Z87,Z87⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5640,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7749 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3422⟩,⟨⟨Z506,(R Z5022 u14 14),Z506,Z506⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z6411 u28 28),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u116 Z2640 116),Z3639⟩,⟨⟨(R u1 Z817 1),(R Z5172 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6890,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 Z2809 126),Z3829⟩,⟨⟨Z1079,Z5474,Z1079,Z1079⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7273,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4749 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4925 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1376,Z5687,Z1376,Z1376⟩,(R (R Z2449 u79 79) u103 103),Z3471⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5042 u14 14),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1659,(R Z6738 u28 28),Z1659,Z1659⟩,Z2665,Z3689⟩,⟨⟨Z877,Z5231,Z877,Z877⟩,⟨(R u38 Z1873 38),Z6912,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2856 127),Z3864⟩,⟨⟨(R Z1127 u94 94),Z5506,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2216 108),(R Z7448 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u62 Z3182 62),(R Z4775 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4831 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1200,Z5563,Z1200,Z1200⟩,⟨(R u108 Z2276 108),Z7581,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3326⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4966 u14 14),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1469,Z5826,Z1469,Z1469⟩,(R u121 Z2538 121),Z3545⟩,⟨⟨(R Z701 u94 94),(R Z5100 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u106 Z1740 106),Z6786,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2741,Z3759⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5295,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z7158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2938 57),Z4403⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4880 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1274 121),Z5593,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2330,(R Z7646 u28 28),Z2330,Z2330⟩,Z3375⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4987 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1554,Z6215,Z1554,Z1554⟩,(R u116 Z2590 116),Z3609⟩,⟨⟨Z777,(R Z5131 u84 84),Z777,Z777⟩,⟨Z1794,(R Z6847 u28 28),Z1794,Z1794⟩,(R u62 Z2777 62),Z3801⟩,⟨⟨Z1054,Z5429,Z1054,Z1054⟩,⟨(R (R Z2077 u102 102) u103 103),Z7227,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3018,(R (R Z4734 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4909 u14 14) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u126 (R u106 Z2386 106) 126),Z7798,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3430⟩,⟨⟨Z519,(R Z5027 u14 14),Z519,Z519⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6549 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u116 Z2645 116),Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5187 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1849 108),Z6894,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2825,Z3833⟩,⟨⟨Z1088,Z5479,Z1088,Z1088⟩,⟨(R u106 Z2169 106),(R Z7401 u28 28),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z3060 121),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4931 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1385,Z5694,Z1385,Z1385⟩,(R (R Z2475 u44 44) u64 64),Z3498⟩,⟨⟨(R Z620 u14 14),(R Z5049 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1674 1),Z6747,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2697 116),Z3716⟩,⟨⟨(R u90 Z899 90),Z5240,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6976,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,Z2888,Z3874⟩,⟨⟨(R u7 Z1137 7),Z5515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2222 108),Z7493,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u62 Z3193 62),(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4842 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1222 72),Z5569,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u108 Z2285 108),(R Z7589 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R Z4972 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z5845,Z1473,Z1473⟩,(R u121 Z2547 121),Z3550⟩,⟨⟨(R u7 Z710 7),(R Z5107 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1753 106),(R Z6796 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2749,Z3764⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5301,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),Z7202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57),Z4481⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4885 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1280 121),Z5618,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z7690 u28 28),Z2339,Z2339⟩,Z3385⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4994 u14 14),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1564,Z6323,Z1564,Z1564⟩,(R u116 Z2602 116),Z3614⟩,⟨⟨(R Z783 u8 8),(R Z5136 u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R Z1815 u67 67),Z6863,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u62 (R u38 Z2786 38) 62),Z3808⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5446,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7248 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z3032 57),(R (R Z4739 u14 14) u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4915 u14 14) u84 84),Z161,Z161⟩,⟨(R Z1364 u28 28),Z5675,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2402,Z3439⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5032 u14 14),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1638,Z6713,Z1638,Z1638⟩,(R u116 Z2649 116),Z3656⟩,⟨⟨(R u65 Z849 65),Z5213,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1854 116),Z6900,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2831,Z3841⟩,⟨⟨Z1101,Z5491,Z1101,Z1101⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7413 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4935 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,Z5702,Z1390,Z1390⟩,(R (R Z2480 u44 44) u64 64),Z3506⟩,⟨⟨Z631,(R Z5058 u84 84),Z631,Z631⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2704 116),Z3733⟩,⟨⟨(R Z913 u84 84),Z5250,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1925 38),(R Z6996 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R Z2904 u52 52) u64 64),Z3878⟩,⟨⟨(R u7 Z1145 7),Z5525,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,(R Z7512 u28 28),Z2226,Z2226⟩,(R u127 Z3254 127),(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4846 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5579,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2304,(R Z7594 u28 28),Z2304,Z2304⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z4976 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,Z5858,Z1490,Z1490⟩,Z2556,Z3575⟩,⟨⟨(R u7 Z719 7),(R Z5112 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6810,Z1765,Z1765⟩,Z2764,Z3780⟩,⟨⟨Z982,Z5308,Z982,Z982⟩,⟨(R u38 Z2041 38),Z7207,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u121 Z2956 121),Z4631⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4894 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1328 90),Z5632,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2346 u125 125),(R Z7741 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3412⟩,⟨⟨Z497,(R Z4998 u14 14),Z497,Z497⟩,⟨Z1580,(R Z6363 u28 28),Z1580,Z1580⟩,Z2632,Z3619⟩,⟨⟨(R u72 Z804 72),(R Z5163 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1819,Z6886,Z1819,Z1819⟩,(R u62 (R u38 Z2792 38) 62),Z3825⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5450,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2123 121),(R Z7256 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121),(R (R Z4745 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4919 u14 14) u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1370,Z5682,Z1370,Z1370⟩,(R Z2427 u63 63),Z3446⟩,⟨⟨Z548,(R Z5037 u14 14),Z548,Z548⟩,⟨(R (R Z1654 u94 94) u128 128),Z6725,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2656,Z3672⟩,⟨⟨(R u65 Z856 65),Z5222,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z6906,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2850 u63 63),Z3860⟩,⟨⟨Z1115,Z5497,Z1115,Z1115⟩,⟨Z2204,(R Z7434 u28 28),Z2204,Z2204⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4957 u14 14),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u90 Z1421 90),Z5793,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u108 Z2493 108),Z3517⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5071 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z6758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R Z2714 u84 84) 116),Z3739⟩,⟨⟨Z922,Z5254,Z922,Z922⟩,⟨(R u38 Z1936 38),Z7046,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u116 Z2911 116),(R Z4033 u76 76)⟩,⟨⟨Z1182,Z5529,Z1182,Z1182⟩,⟨Z2233,Z7516,Z2233,Z2233⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4818 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26665 ok26665)
