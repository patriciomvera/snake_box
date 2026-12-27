import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s30178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 1116998268757737512) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 7674755338759085572108) (lf 13624729795) (lf 13624729795)) (lf 141302345375905)) (node (node (lf 9740061023700435124228) (lf 112159514787880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 1116998268757737524) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 104465953980478) (lf 50033081294923) (lf 50033081294923)) (lf 1657385143260479568)) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 8265096213702441074752) (lf 105564995960976) (lf 105564995960976)) (lf 123709085573325) (lf 3178761)) (node (node (lf 50029725442067) (lf 1116978477548339228) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559227) (lf 7969732104954111623176) (lf 12953559227) (lf 12953559227)) (lf 16711950553) (lf 3522869))) (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 15435874344) (lf 11476967587) (lf 11476967587)) (node (lf 1679557) (lf 828752501322055700) (lf 1679557) (lf 1679557)) (lf 61029942616135)) (node (node (lf 81000833945388945089052676) (lf 102263641554996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 16643981364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710789) (lf 1044936279626416164) (lf 59928551710789) (lf 59928551710789)) (lf 958517)) (node (node (lf 10403094675) (lf 327704) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 136353133035596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1728707) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 7527136358968959959068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 5534689831825006821388) (lf 106115691405487) (lf 106115691405487)) (lf 999920078253867210) (lf 3375425))) (node (node (node (lf 2483101701) (lf 9060122648) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 105564659515436) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695943) (lf 7674755343157132083220) (lf 1695943) (lf 1695943)) (lf 1108013067185733798)) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8265123229802647207990) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 882806693846089776) (lf 121509793800333) (lf 121509793800333)) (lf 141303956185273)) (node (node (lf 46731190509573) (lf 12885426200) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 747674511809495052) (lf 105015642841239) (lf 105015642841239)) (lf 990909030104334484) (lf 3244315)) (node (node (lf 103914654638229) (lf 123155772080156) (lf 103914654638229) (lf 103914654638229)) (node (lf 21475369008) (lf 8781316788803793485836) (lf 21475369008) (lf 21475369008)) (lf 1826911) (lf 3162443))) (node (node (node (lf 13221666949) (lf 819740903148535836) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 954863182198259764) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077637) (lf 828753601236353050) (lf 15638077637) (lf 15638077637)) (lf 893005)) (node (node (lf 1695883) (lf 12483387450) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 8043735281518988918842) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1071965575314260038) (lf 7449862223) (lf 7449862223)) (lf 141303889002688)) (node (node (lf 10256632912558071889926) (lf 819740897712603164) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16644571321) (lf 6051198663690790535176) (lf 16644571321) (lf 16644571321)) (lf 1108007568621060246) (lf 3457321)) (node (node (lf 6375596055) (lf 136347495333928) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 7674593209172499939340) (lf 141300197630113) (lf 141300197630113)) (lf 53332690018385) (lf 3539285)))) (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 1117004865827602472) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734412128323) (lf 828744804740546580) (lf 46734412128323) (lf 46734412128323)) (lf 9445746397716005126304)) (node (node (lf 1138699) (lf 126453166161960) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 1008918473160097844) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 972881983854805054) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974931)) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 9150566950839874437184) (lf 3959857203) (lf 3959857203)) (lf 123709085556881) (lf 3293449)) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 7969741112153366380552) (lf 12953559197) (lf 12953559197)) (lf 1794139) (lf 3522871))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 954857684640104492) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 828755799856988180) (lf 14295867589) (lf 14295867589)) (lf 65428391780423)) (node (node (lf 112710479126669) (lf 112155286732811) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 9150422830154240180278) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 8560081975002093977638) (lf 59928820162573) (lf 59928820162573)) (lf 16712130791)) (node (node (lf 12013723795) (lf 102258474123288) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161687) (lf 126458065109076) (lf 65425170161687) (lf 65425170161687)) (lf 1744981) (lf 3227925)) (node (node (lf 156132597514260) (lf 9150449837458353291292) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (lf 999919527894007962) (lf 3522881))) (node (node (node (lf 4630618117) (lf 105557411430411) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8265096202707324796972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 8191327227616722354196) (lf 15503843527) (lf 15503843527)) (lf 66527500754985)) (node (node (lf 385035) (lf 12214919222) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 1044936280431722544) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058410315055288)) (node (node (lf 117108525670533) (lf 13690830872) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 101166076616740) (lf 135802505322647) (lf 135802505322647)) (lf 16577716441) (lf 3375389)) (node (node (lf 121506572181645) (lf 837764092583575592) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 7305604284502109274124) (lf 106115691389105) (lf 106115691389105)) (lf 1576312652513886238) (lf 3342667))) (node (node (node (lf 188423) (lf 837755301926486044) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 864793387331960884) (lf 26940786647049) (lf 26940786647049)) (node (lf 15637979273) (lf 7969786158045244817434) (lf 15637979273) (lf 15637979273)) (lf 7449927727)) (node (node (lf 1433759) (lf 954875276826345483) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8560262142076933308496) (lf 16040730831) (lf 16040730831)) (lf 3219847)) (node (node (lf 12282224791) (lf 981870486713860124) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909018) (lf 7969660047360073564168) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1777753) (lf 3260715)) (node (node (lf 12819112095) (lf 918834384642424872) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 7453277316283856453644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123710025212113) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 1008911880453062800) (lf 14227767336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1459212463857246212) (lf 8559982885914686996500) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 6913024035)) (node (node (lf 614411) (lf 819749693805658123) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1008922871206674484) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698520779) (lf 828753601907441700) (lf 14698520779) (lf 14698520779)) (lf 679987)) (node (node (lf 14027202705) (lf 837755296490422296) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 136352327729216) (lf 12550856883) (lf 12550856883)) (lf 6107603027) (lf 3244301)) (node (node (lf 102814874558611) (lf 100066027552796) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 8560081958509419560968) (lf 35738356244535) (lf 35738356244535)) (lf 12765696389844702937114) (lf 3473723))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 6863008545114027376684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468216364241534982) (lf 855785094202769428) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 131407277777063)) (node (node (lf 112711552966797) (lf 119852807651339) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 105565330604086) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 909828290939273254) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 12214255640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 123159932829786) (lf 105015777091763) (lf 105015777091763)) (lf 12544308434414017740820) (lf 3227927)) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299327646) (lf 7010429357724455305228) (lf 864796144299327646) (lf 864796144299327646)) (lf 14832853149) (lf 3227973))) (node (node (node (lf 9463472261) (lf 119856096296984) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 13356277897) (lf 972865490509299734) (lf 13356277897) (lf 13356277897)) (lf 16712016103)) (node (node (lf 81605370723245044590002182) (lf 954865384644313146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8265006138411358617658) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 882809992917844030) (lf 5436465223) (lf 5436465223)) (lf 208915397509228)) (node (node (lf 116558232961156) (lf 14630469656) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 101166881923120) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967005335) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 11543085096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744817) (lf 8781343810401557757964) (lf 141300197744817) (lf 141300197744817)) (lf 123710025195727) (lf 3178833))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 1008908577555300404) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638143113) (lf 7969930273233320935450) (lf 15638143113) (lf 15638143113)) (lf 131407076245678)) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8486511182484352008250) (lf 4362477613) (lf 4362477613)) (lf 14966972615) (lf 3285391)) (node (node (lf 48929945346057) (lf 7527046286976412385308) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276699) (lf 738678308946083848) (lf 105015911276699) (lf 105015911276699)) (lf 66526963769369) (lf 3506477)) (node (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 891813890684928012) (lf 4765294659) (lf 4765294659)) (lf 123710025179297) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 14630469672) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 972865490375082004) (lf 117111747289283) (lf 117111747289283)) (lf 15570862244)) (node (node (lf 1663115) (lf 981879282806915083) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 14630469684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 7969786163542802956324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1728691)) (node (node (lf 1812111379) (lf 10469212184) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (lf 14698586323) (lf 3162383)) (node (node (lf 120409073868947) (lf 8043618171436002656284) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 1044936277747367944) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 121510733373595) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 1105931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 8264979109117012951084) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 972878684514615316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135805189808295)) (node (node (lf 7527046286980976582794) (lf 425995) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123788) (lf 112162400469046) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 1044936279760633894) (lf 112713566560397) (lf 112713566560397)) (lf 1693419988264583272)) (node (node (lf 29139004497941) (lf 1116994970222805016) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (lf 119311307415701) (lf 3408153)) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (lf 14832804045) (lf 3227975))) (node (node (node (lf 10000375941) (lf 196619) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 136350985551916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638143175) (lf 738678310154043418) (lf 15638143175) (lf 15638143175)) (lf 1949866)) (node (node (lf 1433745) (lf 1116994971229945914) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8265060181606887161914) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1044939579503476798) (lf 6375989323) (lf 6375989323)) (lf 17181671612)) (node (node (lf 30238247673875) (lf 15435874328) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261814) (lf 7231754255613330292744) (lf 136352328261814) (lf 136352328261814)) (lf 16577716375) (lf 3227943)) (node (node (lf 2080595991) (lf 112155286732840) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 972865489838211084) (lf 106115557105825) (lf 106115557105825)) (lf 14967070927) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 3489988619) (lf 22541666164741) (lf 22541666164741)) (node (lf 90067113590792198824411146) (lf 954868679756480564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874094915720) (lf 792723705108496420) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7315726417)) (node (node (lf 3288473609) (lf 1117012563415990362) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 136351925076026) (lf 106114751766673) (lf 106114751766673)) (lf 6510223437) (lf 3449251)) (node (node (lf 1269787) (lf 864776894657495068) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 972865489569775624) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101272277) (lf 3391797)) (node (node (lf 106113677910173) (lf 1116994970222805032) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570617411) (lf 7969849200743446724620) (lf 5570617411) (lf 5570617411)) (lf 123709890961569) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 12885426216) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 7969903243938975268876) (lf 14161633475) (lf 14161633475)) (lf 9445746397716005191888)) (node (node (lf 9740061028098481635332) (lf 116553870016523) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (node (lf 50032947060803) (lf 108864000491590) (lf 50032947060803) (lf 50032947060803)) (lf 1657385143260479536)) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 105564995944592) (lf 9150539929242110165056) (lf 105564995944592) (lf 105564995944592)) (lf 15101206735) (lf 3211529)) (node (node (lf 50031738724379) (lf 10469408796) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 8560027915313891016712) (lf 12685107373) (lf 12685107373)) (lf 2040025) (lf 3359031))) (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 1745093) (lf 6494001592850987663380) (lf 1745093) (lf 1745093)) (lf 61029942616103)) (node (node (lf 81000834017446539126980612) (lf 102258474123275) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7527109351664846848054) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 828755801064947750) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 12013707411) (lf 954857684640038936) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 119860995244116) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1728659) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 7822284264148849655836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 5682263784414951669772) (lf 106115691405471) (lf 106115691405471)) (lf 999920078253867162) (lf 3408193))) (node (node (node (lf 4630585349) (lf 100064618266648) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 7822338316140471222316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1892551) (lf 7969903248337021779988) (lf 1892551) (lf 1892551)) (lf 1908841)) (node (node (lf 385041) (lf 954863182198259723) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769924) (lf 891813893100847152) (lf 990906280989769924) (lf 990906280989769924)) (lf 141303956054201)) (node (node (lf 46732801187861) (lf 954875276826345496) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 101164466003980) (lf 100617327796375) (lf 100617327796375)) (lf 990910679573102740) (lf 3277083)) (node (node (lf 121506840682645) (lf 126454307012636) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421881) (lf 6125012663782550487052) (lf 106115691421881) (lf 106115691421881)) (lf 53332690034767) (lf 3195211))) (node (node (node (lf 13221798021) (lf 819740897712504843) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1035927976698888244) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027366537) (lf 7674611231267590848538) (lf 14027366537) (lf 14027366537)) (lf 892973)) (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 8265096210403906191418) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 936859785516154954) (lf 14027448523) (lf 14027448523)) (lf 3162371)) (node (node (lf 10256632915856673923078) (lf 837755296490520604) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 6124985639985762959368) (lf 1531963) (lf 1531963)) (lf 1108004269683425430) (lf 3162411)) (node (node (lf 6375858207) (lf 426024) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 7969741114352389636108) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 193520556818520) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 1008911880453079196) (lf 13690830888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953868503918561476612) (lf 7969669061156398088212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9445746397715736690848)) (node (node (lf 106507) (lf 1105960) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 1035940071326974004) (lf 12550758563) (lf 12550758563)) (node (lf 120410416455883) (lf 972886381901316166) (lf 120410416455883) (lf 120410416455883)) (lf 974899)) (node (node (lf 14026940553) (lf 16643981323) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 119859653066816) (lf 3557187619) (lf 3557187619)) (lf 15101206673) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 7822239228152575868956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 8560036922513145774088) (lf 12684992669) (lf 12684992669)) (lf 52232909840411) (lf 3359035))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 801734203301724323) (lf 1035922479140732972) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13758931077) (lf 828759098391920660) (lf 13758931077) (lf 13758931077)) (lf 61029808136231)) (node (node (lf 112711552868493) (lf 116557292929076) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 855785095410728998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2040055)) (node (node (lf 14161207443) (lf 123151745187864) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 136353669906516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 48933972254741) (lf 3326229)) (node (node (lf 156132597514252) (lf 105563585773596) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (lf 15101305051) (lf 3547567))) (node (node (node (lf 2483200005) (lf 112159246352408) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 8486457131592242069548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027382981) (lf 8560289130689348747284) (lf 14027382981) (lf 14027382981)) (lf 8121032745)) (node (node (lf 385055) (lf 12214255627) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989720716) (lf 7969930285327948841008) (lf 990906280989720716) (lf 990906280989720716)) (lf 1121531562716496056)) (node (node (lf 85771907383428) (lf 1035944469373550616) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 936838890701586468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967054487) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 918828887084204072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7453178237092054122508) (lf 106115691389089) (lf 106115691389089)) (lf 1576312652513787934) (lf 3375437))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 918836583665713204) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143185) (lf 936849887898239002) (lf 15638143185) (lf 15638143185)) (lf 1648378493358686254)) (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 26941189365801) (lf 8265123232001670463546) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893198023) (lf 8781623070961850581072) (lf 13893198023) (lf 13893198023)) (lf 3227907)) (node (node (lf 819742003734659206) (lf 1008892084880736284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 8559955857719852957704) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 66526963769429) (lf 3309867)) (node (node (lf 14966595743) (lf 954863182198259752) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 7674638245168773726220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123710025212065) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1008926169741606952) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 738678309751390228) (lf 13758931139) (lf 13758931139)) (lf 15637979301)) (node (node (lf 1155211) (lf 837764092583575563) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1035944469373550644) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 7969741127546529169444) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252833928) (lf 954848888546885656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 8043735291414593568844) (lf 12282388643) (lf 12282388643)) (lf 6107586627) (lf 3260685)) (node (node (lf 120407060603027) (lf 7084387479601361141788) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 855785093397463048) (lf 35738356244511) (lf 35738356244511)) (lf 12765696388194831515674) (lf 3506491))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 7527091331768779194412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736546106338197510) (lf 891813891221798932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 128108608413863)) (node (node (lf 6346382602072256233604) (lf 136348502523956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 7822338321638029361206) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 936849888703545382) (lf 121510062301387) (lf 121510062301387)) (lf 2023607)) (node (node (lf 1220629) (lf 864793387331960856) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 126458467762266) (lf 101717107957927) (lf 101717107957927)) (lf 12544308436063486509076) (lf 3277079)) (node (node (lf 103914654638235) (lf 8265096193911231774748) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144299262110) (lf 7231790286609372577804) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101305045) (lf 3342661))) (node (node (node (lf 10000343173) (lf 126452897726488) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 9150593961442522431532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335815) (lf 828753600967917590) (lf 14564335815) (lf 14564335815)) (lf 2040041)) (node (node (lf 1187979) (lf 954865381221548043) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9150449853951027707962) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 891817192172601406) (lf 6376005711) (lf 6376005711)) (lf 2105565)) (node (node (lf 954848892909928580) (lf 1035951066443415576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 114361558327376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14161600663) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 100059182432296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744801) (lf 738678309214519308) (lf 141300197744801) (lf 141300197744801)) (lf 123710025195679) (lf 3211601))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929608) (lf 1035930175722176564) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044953874766020804) (lf 8560226083593100328986) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 7449944145)) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (node (lf 4362477609) (lf 9150593969139103825978) (lf 4362477609) (lf 4362477609)) (lf 16040714439) (lf 3318163)) (node (node (lf 48929945329673) (lf 8043555121041219354652) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 747685508200841224) (lf 105015911211163) (lf 105015911211163)) (lf 1549291054346960920) (lf 3211569)) (node (node (lf 12819095703) (lf 918836583665713192) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 909828289194442764) (lf 5033730115) (lf 5033730115)) (lf 141302345490641) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 1035951066443415592) (lf 3422871587) (lf 3422871587)) (node (lf 13758931139) (lf 1044923084413141012) (lf 13758931139) (lf 13758931139)) (lf 1605796)) (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1035951066443415604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 8560081973902582349860) (lf 1679437) (lf 1679437)) (lf 16510501042)) (node (node (lf 1812127763) (lf 3489988632) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 119860458373196) (lf 837769598262853778) (lf 837769598262853778)) (lf 14295916739) (lf 3211535)) (node (node (lf 6862900449933387776138) (lf 8264979100320919928860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 7453367386077380771848) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 122610245066955) (lf 3277119))) (node (node (node (lf 1089541) (lf 85770966892568) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9150422824656682041388) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 999900282278887444) (lf 13893165251) (lf 13893165251)) (lf 1108016365787996358)) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 8265096208204882935862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849485) (lf 1071957877524906022) (lf 121509793849485) (lf 121509793849485)) (lf 1693419988264583256)) (node (node (lf 46731190542357) (lf 12482723864) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 136354877866086) (lf 135802505339063) (lf 135802505339063)) (lf 990910679573217476) (lf 3490073)) (node (node (lf 103914386186381) (lf 119857237147676) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 7969660049559096819724) (lf 175926223028272) (lf 175926223028272)) (lf 14832803997) (lf 3260743))) (node (node (node (lf 11074117765) (lf 774704906874748956) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 837769590141796404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253833) (lf 101165808435226) (lf 14564253833) (lf 14564253833)) (lf 15973564586)) (node (node (lf 1695889) (lf 12482723847) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 909834889216999492) (lf 7449731147) (lf 7449731147)) (lf 17249018081)) (node (node (lf 30238650343447) (lf 16643981336) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 7453115184498247565320) (lf 136352328261814) (lf 136352328261814)) (lf 16577519767) (lf 3260711)) (node (node (lf 4228112411) (lf 116553870114856) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 828752500785184780) (lf 106115288670369) (lf 106115288670369)) (lf 14967070879) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 9328558120) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 981890277923356724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874766020744) (lf 792724804620124198) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7315726385)) (node (node (lf 5435957257) (lf 14630469639) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 7822338327135587500096) (lf 864788446912544912) (lf 864788446912544912)) (lf 53331750395921) (lf 3482023)) (node (node (lf 32437673631771) (lf 918820090991247388) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844155546) (lf 6125057697579801018376) (lf 855787295844155546) (lf 855787295844155546)) (lf 1777877) (lf 3424565)) (node (node (lf 123705863954589) (lf 12482723880) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 7453367388276404027404) (lf 13356277955) (lf 13356277955)) (lf 123709890896033) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 954875276826345512) (lf 123708011454609) (lf 123708011454609)) (node (lf 945866985711370435) (lf 8560199054298754662412) (lf 945866985711370435) (lf 945866985711370435)) (lf 8302034753247350751392)) (node (node (lf 9740061028098951421958) (lf 119852807553035) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550774955) (lf 954875276826345524) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 118759605141592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657384043480219696)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (lf 15101206733) (lf 3227913)) (node (node (lf 50031738740763) (lf 6863008536317934354460) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 6494001586253917896712) (lf 12685107357) (lf 12685107357)) (lf 15101272277) (lf 3408183))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 819749693805723692) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 828753600833699860) (lf 14295801989) (lf 14295801989)) (lf 57731273252903)) (node (node (lf 86321394720901) (lf 105557411659787) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511147) (lf 7822257256844736544822) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551710733) (lf 828759099599880230) (lf 59928551710733) (lf 59928551710733)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1008900880973791256) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8486511196778003169364) (lf 1499191) (lf 1499191)) (lf 14698569923) (lf 3178773)) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 720657313635139596) (lf 106115691372719) (lf 106115691372719)) (lf 999920078253801626) (lf 3440961))) (node (node (node (lf 1409392645) (lf 102263641554968) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 9150503889449974857772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165251) (lf 8560199058696801173524) (lf 13893165251) (lf 13893165251)) (lf 8121032807)) (node (node (lf 647185) (lf 981884783385329718) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8486511180285328752694) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 936849889374634032) (lf 936861435992506508) (lf 936861435992506508)) (lf 136904835801273)) (node (node (lf 83418980732527781374738436) (lf 1008918473160097816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 87970863341588) (lf 105015642742935) (lf 105015642742935)) (lf 14564352151) (lf 3293467)) (node (node (lf 103914654638221) (lf 136349911810076) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 6272586616372495335436) (lf 106115691421873) (lf 106115691421873)) (lf 1576312652513886286) (lf 3244363))) (node (node (node (lf 1105927) (lf 837755301658050588) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1116992771199516724) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143173) (lf 828759098794573850) (lf 15638143173) (lf 15638143173)) (lf 7315497005)) (node (node (lf 1433735) (lf 12885426187) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 8486457139288823463994) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 972891881070067792) (lf 14027448519) (lf 14027448519)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 6493920521460625080328) (lf 34638576050203) (lf 34638576050203)) (lf 1108007568620961942) (lf 3195179)) (node (node (lf 10805829787) (lf 837769590141796392) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 7453250294686092181516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 193520556818512) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 1035944469373550632) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459208065340948484) (lf 828747003763834900) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9445746396616225063072)) (node (node (lf 221195) (lf 327691) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1117004865827602484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 972888580924571722) (lf 13893214411) (lf 13893214411)) (lf 1007699)) (node (node (lf 11879587985) (lf 85764591550488) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (lf 1008921229322190992) (lf 3178765)) (node (node (lf 102815008792731) (lf 8264961085922410414108) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 828759097586614280) (lf 864795044787617948) (lf 864795044787617948)) (lf 12765696389844703002698) (lf 3391803))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1116987273641361452) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 7969786154746709934100) (lf 14295801989) (lf 14295801989)) (lf 135805726957799)) (node (node (lf 95118293049477) (lf 116553870114827) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 7822284278442500816950) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 882806693175001126) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130743)) (node (node (lf 12013756563) (lf 136347495333912) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8486511200076538052698) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12544308436063486623812) (lf 3162391)) (node (node (lf 1279038238836817932) (lf 7822338307344378200092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 6493920523659648335884) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14832853205) (lf 3178821))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253893) (lf 7969687076654419230742) (lf 14564253893) (lf 14564253893)) (lf 16712016103)) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 7527136375461634375738) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 8560262124484747264048) (lf 1695823) (lf 1695823)) (lf 1007707)) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 101166210834470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564253847) (lf 3440925)) (node (node (lf 8117288054694580748428) (lf 954857684640038952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744825) (lf 7674539165976971395084) (lf 141300197744825) (lf 141300197744825)) (lf 1576312102422429726) (lf 3391821))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 954865381221548084) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564335753) (lf 7969849208440028119066) (lf 14564335753) (lf 14564335753)) (lf 16040911055)) (node (node (lf 1695919) (lf 1117004866834595916) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 9150566947541339553850) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 8781695132953935151192) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 13745439023113) (lf 1116978477548240924) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 720658412878348296) (lf 105016045559963) (lf 105016045559963)) (lf 53332287332377) (lf 3391789)) (node (node (lf 10671579287) (lf 1035927976698888232) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 855785093665898508) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025179345) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1035947767908483112) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 747685509006147604) (lf 14295802051) (lf 14295802051)) (lf 1900740)) (node (node (lf 1269899) (lf 918828887084204043) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1117009263874179124) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 8560036937906308562980) (lf 14698537163) (lf 14698537163)) (lf 2023635)) (node (node (lf 1204243) (lf 1008892084880637976) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8265096220299510841420) (lf 12282388627) (lf 12282388627)) (lf 6107586579) (lf 3293453)) (node (node (lf 120409073885339) (lf 7527109337371195686940) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 891813890416492552) (lf 34638576148527) (lf 34638576148527)) (lf 122610379350219) (lf 3522875))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 9150404810258172526636) (lf 11611185315) (lf 11611185315)) (node (lf 1468229558381068294) (lf 909828289731313684) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 135805726941383)) (node (node (lf 7526974222789667537028) (lf 425991) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580123812) (lf 8043699250522946633782) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 972878685722574886) (lf 114912724082829) (lf 114912724082829)) (lf 2039929)) (node (node (lf 46730922074131) (lf 954865381221548056) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (lf 117112149942421) (lf 3293463)) (node (node (lf 121506840682651) (lf 8486457122796149047324) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144030826654) (lf 7305577262904345001996) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101305037) (lf 3162439))) (node (node (node (lf 11074084997) (lf 136348502523928) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077639) (lf 828759098526138390) (lf 15638077639) (lf 15638077639)) (lf 16040681643)) (node (node (lf 1187975) (lf 954865384912748602) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 936853188446388286) (lf 7449747535) (lf 7449747535)) (lf 2105533)) (node (node (lf 116558702747780) (lf 1117015860944044056) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 5460866824533992112136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577716423) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 102258474123304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 101165808320524) (lf 106115557171377) (lf 106115557171377)) (lf 15101321423) (lf 3244369))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331913224) (lf 12482723892) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972891882010476680) (lf 8781587012478017601562) (lf 972891882010476680) (lf 972891882010476680)) (lf 7449944113)) (node (node (lf 3288473613) (lf 14227767307) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 123157785346106) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 16040845519) (lf 3326211)) (node (node (lf 1261056275853262868) (lf 9150359765465805717532) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 102816351084699) (lf 792721504474628104) (lf 102816351084699) (lf 102816351084699)) (lf 1549304248486494232) (lf 3244337)) (node (node (lf 14966579351) (lf 954865381221548072) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 936849886958714892) (lf 6644342851) (lf 6644342851)) (lf 123710025113761) (lf 3244383)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 1117015860944044072) (lf 6644097059) (lf 6644097059)) (node (lf 14295802051) (lf 6125057704176870785044) (lf 14295802051) (lf 14295802051)) (lf 15570862244)) (node (node (lf 42334217805837) (lf 100064618266676) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 15033172020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921925) (lf 855785095276511268) (lf 44535388921925) (lf 44535388921925)) (lf 991349)) (node (node (lf 5570256915) (lf 102258474024984) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703204) (lf 9150593979034708475980) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14295916691) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 9150422815860589019164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 7674728314962298044424) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 122610245001371) (lf 3309887))) (node (node (node (lf 872488965) (lf 9060024344) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 102266124582956) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630403) (lf 1071957876316946452) (lf 1630403) (lf 1630403)) (lf 1108016365787996326)) (node (node (lf 139275) (lf 837769590141796363) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 8486457137089800208438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 828759099868315690) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988130267224)) (node (node (lf 46730922074117) (lf 954868679756480536) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 101164197568520) (lf 101717107859607) (lf 101717107859607)) (lf 990910679573217428) (lf 3162395)) (node (node (lf 121506572230797) (lf 8486511165991677591580) (lf 121506572230797) (lf 121506572230797)) (node (lf 21475369022) (lf 8191020978444014092300) (lf 21475369022) (lf 21475369022)) (lf 14832738461) (lf 3293511))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 864791188308672564) (lf 26940786663461) (lf 26940786663461)) (node (lf 15637995657) (lf 909815095994433562) (lf 15637995657) (lf 15637995657)) (lf 1654954)) (node (node (lf 1302667) (lf 12483354682) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 936856486981271620) (lf 6375989319) (lf 6375989319)) (lf 17249018049)) (node (node (lf 84022336846697872777953286) (lf 774704900767809564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513974) (lf 7674476113383164837896) (lf 16644513974) (lf 16644513974)) (lf 1108007568621060294) (lf 3309863)) (node (node (lf 6375596059) (lf 119852807651368) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 828753600296828940) (lf 141300197695665) (lf 141300197695665)) (lf 1008928926708908190) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 100059182333963) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833034) (lf 1008911876090232884) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044953874766004360) (lf 101166211137574) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7315529777)) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 112163071557696) (lf 105564995961004) (lf 105564995961004)) (lf 12396644407632502292496) (lf 3514795)) (node (node (lf 50029859676187) (lf 954848888547082268) (lf 50029859676187) (lf 50029859676187)) (node (lf 846779546229620890) (lf 6493992579054663139336) (lf 846779546229620890) (lf 846779546229620890)) (lf 16711885013) (lf 3473717)) (node (node (lf 123708011454623) (lf 954868679756480552) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 7453376395475658784780) (lf 13624713411) (lf 13624713411)) (lf 123709622460577) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 1008918473160097832) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 720658413683654676) (lf 1613893) (lf 1613893)) (lf 9445746397716005191840)) (node (node (lf 79174032212100) (lf 123151745089547) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649251) (lf 981896874993221684) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 130854233047150) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1007735)) (node (node (lf 10805715081) (lf 15435874315) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 8265123235300205346880) (lf 3691421747) (lf 3691421747)) (lf 14027432081) (lf 3260681)) (node (node (lf 85231410240267290920763402) (lf 7084369465202851627036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 828753600028393480) (lf 12953559213) (lf 12953559213)) (lf 16711950553) (lf 3424567))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 1613957) (lf 8560036929110215540756) (lf 1613957) (lf 1613957)) (lf 56631493189671)) (node (node (lf 95118293082253) (lf 112159246352436) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 8264979114614571089974) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7969786164642314584102) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (lf 14698569875) (lf 3195157)) (node (node (lf 15944730714125) (lf 8265006121918684200988) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 6051198665889813790732) (lf 106115691372703) (lf 106115691372703)) (lf 990912328639266970) (lf 3506497))) (node (node (node (lf 2483134469) (lf 102258473893899) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 7969930269934786052116) (lf 15503777987) (lf 15503777987)) (lf 7047274537)) (node (node (lf 253963) (lf 1116992772206690358) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769868) (lf 972878686393663536) (lf 990906280989769868) (lf 990906280989769868)) (lf 1153058410315186392)) (node (node (lf 117108525670547) (lf 1117004865827602456) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 101165002874900) (lf 135802505322663) (lf 135802505322663)) (lf 14967054535) (lf 3326235)) (node (node (lf 121506840682637) (lf 94561490010152) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 6493947545257412608012) (lf 106115691421857) (lf 106115691421857)) (lf 12913153249393756454942) (lf 3260747))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 12214255668) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564237449) (lf 7674638252865355120666) (lf 14564237449) (lf 14564237449)) (lf 1957999)) (node (node (lf 1695879) (lf 954875280248963148) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1071984267011932264) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 12282159251) (lf 954848888546983964) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 828743704423596040) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1108007568218308758) (lf 3244331)) (node (node (lf 10805829783) (lf 864791188308672552) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 828759097855049740) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 193520556769360) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 1008911880453079184) (lf 1117009263874179112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1459212463387459588) (lf 7969687075554907602964) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 6913024067)) (node (node (lf 352267) (lf 94561490010123) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 13690830900) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 6494001601647080685604) (lf 13758980291) (lf 13758980291)) (lf 1007667)) (node (node (lf 14027071633) (lf 85765396856856) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (lf 1728595) (lf 3195149)) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 7969786148149640167432) (lf 1564735) (lf 1564735)) (lf 12765696389844703002650) (lf 3440955))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 11543150636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 8560081965106489327636) (lf 1630279) (lf 1630279)) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 119855827861556) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 891813892429758502) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023655)) (node (node (lf 14161240211) (lf 426008) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 9150593986731289870426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12544308436063486623764) (lf 3211543)) (node (node (lf 88521223397525) (lf 9150503880653881835548) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327662) (lf 828743704692031500) (lf 864796144299327662) (lf 864796144299327662)) (lf 14832853197) (lf 3195205))) (node (node (node (lf 4630814725) (lf 119855827861528) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 116559775957036) (lf 100617059360931) (lf 100617059360931)) (node (lf 15637995717) (lf 101165808402454) (lf 15637995717) (lf 15637995717)) (lf 1908967)) (node (node (lf 647215) (lf 918836587893719098) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 7822284280641524072506) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 8781623053369664536624) (lf 5436465227) (lf 5436465227)) (lf 1007675)) (node (node (lf 116558702747794) (lf 14227767320) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 101166881873968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967005383) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 1116987273641295912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 8559982881516640485388) (lf 106115691323553) (lf 106115691323553)) (lf 15101321435) (lf 3490125))) (node (node (node (lf 1122439) (lf 1008892087766876188) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 981886979388424244) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638077577) (lf 7674755346455666966554) (lf 15638077577) (lf 15638077577)) (lf 16040911023)) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703017) (lf 119859250413626) (lf 3288703017) (lf 3288703017)) (lf 16040714443) (lf 3260675)) (node (node (lf 48929945346069) (lf 10469310492) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 828744803935240200) (lf 105015911276715) (lf 105015911276715)) (lf 66526426865689) (lf 3457325)) (node (node (lf 12819095707) (lf 1116992771199516712) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 882806691430170636) (lf 1597507) (lf 1597507)) (lf 141302345490649) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1117012562409111592) (lf 2885984291) (lf 2885984291)) (node (lf 1614019) (lf 101165808386068) (lf 1614019) (lf 1614019)) (lf 1900708)) (node (node (lf 1400971) (lf 954857684640038923) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 14227767348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 828759099465662500) (lf 14698504387) (lf 14698504387)) (lf 2023603)) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 9150539935839179931724) (lf 12550824099) (lf 12550824099)) (lf 1745107) (lf 3326221)) (node (node (lf 120409073901723) (lf 7822257242551085383708) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 972878683709308936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 121510733439131) (lf 3162431))) (node (node (node (lf 1597603) (lf 9060024331) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 7527109346167288709164) (lf 11611185285) (lf 11611185285)) (node (lf 1468229558850871302) (lf 936849887495585812) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 131407143297191)) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 8265060179407863906358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 999900283486847014) (lf 121509793849541) (lf 121509793849541)) (lf 13872496543863466164312)) (node (node (lf 46731190509587) (lf 1008908577555300376) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 126458870415456) (lf 105015777091751) (lf 105015777091751)) (lf 121510599237781) (lf 3326231)) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 7453151215494289850380) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101304989) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1105944) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 126455380754476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027382921) (lf 972878684648833046) (lf 14027382921) (lf 14027382921)) (lf 1949898)) (node (node (lf 1302673) (lf 981886979388424203) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 7822338323837052616762) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 972881985465417790) (lf 5302214727) (lf 5302214727)) (lf 1810621)) (node (node (lf 1237015) (lf 15033171992) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 828739306377019400) (lf 12886417590) (lf 12886417590)) (lf 14966907031) (lf 3162407)) (node (node (lf 1302559) (lf 105557411659816) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 909815095054909452) (lf 106115557171361) (lf 106115557171361)) (lf 15101321375) (lf 3342673))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 918839882200645684) (lf 1400875) (lf 1400875)) (node (lf 1044949476048404616) (lf 747687708834709540) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 7449747505)) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 126456320278586) (lf 106114751783085) (lf 106114751783085)) (lf 1712209) (lf 3350935)) (node (node (lf 1261056275853246472) (lf 94568469331996) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 855787295844221098) (lf 101165808287752) (lf 855787295844221098) (lf 855787295844221098)) (lf 1549304248956297240) (lf 3375413)) (node (node (lf 14966841503) (lf 1008908577555300392) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1071957875780075532) (lf 5033746499) (lf 5033746499)) (lf 141302345490593) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 15033172008) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 6493992585651732906004) (lf 14295867589) (lf 14295867589)) (lf 1892455)) (node (node (lf 80999653353768227677749252) (lf 100059182432267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 15435874356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 972878685588357156) (lf 44535388921869) (lf 44535388921869)) (lf 958549)) (node (node (lf 10134659219) (lf 116553870016536) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 123158993305676) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1794259) (lf 3260687)) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 7674755336560062316552) (lf 106115691405495) (lf 106115691405495)) (lf 120410684874907) (lf 3350935))) (node (node (node (lf 1409359877) (lf 94560952975371) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 9150449846254446313516) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777987) (lf 7969849205141493235732) (lf 15503777987) (lf 15503777987)) (lf 1071984270166769830)) (node (node (lf 139271) (lf 918834384642424843) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 855785096081817648) (lf 121510062301325) (lf 121510062301325)) (lf 141303956185305)) (node (node (lf 46732801155093) (lf 981890277923356696) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 936823497538797576) (lf 135802102669479) (lf 135802102669479)) (lf 972894631594852500) (lf 3195163)) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 8559955859918876213260) (lf 175926223028272) (lf 175926223028272)) (lf 8265136760400524181660) (lf 3342663))) (node (node (node (lf 11074183301) (lf 85770967089180) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 918834384642424884) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335813) (lf 972865490777735194) (lf 14564335813) (lf 14564335813)) (lf 15973564586)) (node (node (lf 1433739) (lf 12482723851) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 112162668904506) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1044943977549987910) (lf 7449731143) (lf 7449731143)) (lf 17248821441)) (node (node (lf 10256524826167014998022) (lf 85765396955164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261814) (lf 720657313366704136) (lf 136352328261814) (lf 136352328261814)) (lf 999917878626533526) (lf 3326247)) (node (node (lf 4228112407) (lf 126450682724392) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 7453232280287582666764) (lf 141300197695649) (lf 141300197695649)) (lf 1843297) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 102258474024971) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 1035933474257109044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 972874287273410608) (lf 1663051) (lf 1663051)) (lf 7047094321)) (node (node (lf 9731940489) (lf 14630469643) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 8043735284817523802176) (lf 97318457409680) (lf 97318457409680)) (lf 14027448525) (lf 3547567)) (node (node (lf 32437539397651) (lf 1008892084880834588) (lf 32437539397651) (lf 32437539397651)) (node (lf 855786745484361882) (lf 828752500516749320) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843417) (lf 3506485)) (node (node (lf 106113677893777) (lf 1035933474257109032) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 7674737324360576057356) (lf 14161584323) (lf 14161584323)) (lf 141302345441441) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p30178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c0514e0b82d6007c6b5473185b60c0238ec06701a2019c38e88130e62382c0ae47b59c361ed271dc08f1b351ee6068871d10261ee47094e399b1a1c0271bc73f0f6d1c6e06887c30e3538d61fb84889c6713d42b34d9f9b3e0342718c2c91ae938be3db87c3904a1f0a716c09705aa03ba38cc06701a21c6441187010102001c6bb4e2b821a0822714c3db040d389e03982d701dd389638188250f5e103270fc1db011a387a711c0db01da0bfa710c3270e11387e08d8e1d864e366a70dc8231c331eb42064e17807a028a70ac0db0601381e07c84d71c0d384670880d09c27019c21b4e118e3a1c1404047238e460342707c0d71c1b03a417f4e0b864a094a704c7050fa9381e13786ed80ce1bb2702c41b0c35369e38c80d09aef35dc12346c58d8a0d6a408c82b10221a4a6c0c06704be010403e47758e0a1dd23aec067008601fa1cdc1d701ae03a41cd83b906011c2603387090ff21d741228013000e3602384c0670e121cd46d34d9f9b3e092a3cdc8070f35380e06b80e9060138066d087408dd3006406886e90dcd1dae3fc876a8f63204c3d847bf8f3e1efa6ffc3c9060137f60df8d408eaf1d5c0684dfb80b60aac6fcc221047137de38d80d08de30d9406886f1030d37d66f083c09b2b087c6ca4df380ce03cc04f807f1be31c143884def8236057213cc36504f137b616c83b29bd7023c13c478d90561e323b4c8070ed137a603780531ad5377e0818dde9bcf04341804de58fae1e7c38b47158ed61fe438a4de385ae0c026d6c09302060abc6d64de190321e926efc2af05fd377616b82529bb71ae46ecc6d1102e20ac4144dd78efa1d8640687609bab110c2b346bb8d3a14442b786ba8dfb1bf43ef4dd39a96178a6e8c643045a185a3f4c82b0fd1373e35386b9065609941dd4dcd85e60eea40cc81b10311c8639080d08fb720ac3ed4dcb8d420c2418f4dc98af214f26e3c309063935c60808d708e4f1c9c41287029b8b13a40774dc389ea177237bc0ff0ded36f63508dbc9af301c40f98d789b7b0c246de476390461d8a2f6c5ed0ac5370610c862b049936fe40987588e0b204c382415f80d2057a6cdc0691b3536f618e8d6106d11e2e41a878a9b77043c2fe820e9b7303ac1db4db78d420c746b186b88e1f20943874dad80b602ca3b2c8250ec9367e6cf87589b3301ac6d647578e32208c38646f78126014405946f38f7e034437b87228dcb1d5c3ae86e50de61c043de8d989b6b1c7406846ed81a21c6438e86e50dda1c043dc8d999b320202219c0d108661c746d9c8130f7136c62ee855c9b5f1d743fc87bc9b5b08641234dab837e081a6d4c3f70871369e03e800502b91dce04f82f50e1e20943b9408780a6021a6d2c0991b47138c0774d9d9b3a03426d0c8130e61367e409871c9b3b1c7c699815c9b37034438e86ed0e6205926ccc0090865365e02d82389ae3024c0df8d708e5b208c3964d8980d236226b9c07d01a235cc3804d9585c601cc19b82529b27201c3a14d7f9afe1d5a6c8c1d902b9363e41187568e7f209439f4d8d90461ed23e3c0d10e3a1bb43dc84308de31cfc374c8250e35002e0c4873f0e861ba4378871b0f8e034400584849b170f3c1d9419f812a067a6c4c11b1b0f034438e86ed0e62057a6c2c0ff010d360e08f816a8e671ccc403875a9b03057403e872d1aff208c3804d7d904a1c9a6bdc6f30eb935e619c816a9aef1d7406886f30e41068e04a81a29aeb086412241a3824e068a6b9c8230e3135c602c80b29adf035c06c83b690171a0c37dc6fb101535b601180370471209e41386d09ad7041c04343b1812a068a1d7c3b101d20eba3c4c41f0b7214ea37fc6ff0f1135866b0878a9ad3089c34d46518ca21b1a35dc52f0fbe1aec37ec6fd103d359e05484ca9acb060c0d44d63902e1de641587788f4334ac01c4783877a0cb43d0877b906a1e0a37cc77b077a1be43d24d61906a1dda6afc31f1a5b1b44696877a9abb111c2024d5b8d3a1aea6acc74d0fbb206c3ee47e78fce20d43a4473b8dfa1cea6abc8350fcd35563f388351029354e101860c9aa31d346a7c81b0ef514562888515081600643d688230dc535362d784910985352e40c881b0ffd3526111822106f9351e11082a9051935162ab854f0261350e0378109010d159620085649a83047c0a54d3f87060df269ec0d701b6177269dc6ab0d951e5e41187969a730e1c36c4d3781b603ac10440018012001400084d10862057c69ac7bb1a67201c3994d3183d61772697c0e101ce00e2696c81b105934ae111869a9a531aac3634d27820e079c1034d2589ea03ba691c5b5098d348608381e70411347e0838d1d80de021a3f8c8230fe1346e08f814c842316d4265420b8422035c1054d19821a345e1ed83009a2b13f43da88230fa1344e16d86708acb026427584988abf159434a855e8be718042fd86d88bd317cc2f486d89a23112c2af4d0d81320ff46864d0f83d617d427385dc9a1b12c427184989a171b441dd882910561e8a684c38b0db1341e1c48d058b7a1b62681c6d10fce20d44134d01844a0a3267fc29b19fb1b443b7880d105d33ee2da86d899f318dc678450b8a06142c0774cf7825e067267ac69d0d4e1aea28ec51b0a3a00e2679c6cf061e0e441b34cf1844a0b7412d44ab8cc212aa677c2f10cc60a6a35bc69d0d6d) (ReplayFast.packedGroup 6 0x23404581aa9de71b7c36c4ef18a22164a777c06b0f7a36cc6bd8db5001e091a776c093020203ba775c01f04713ba62d785a69dcf017405a4ee58e1e1eda771c4391dc338e40404e3d83d6043c71e4edf80d2208c69a81649dbb010c07c826f01013b6e2db81d49db3014405a4ed7824e07322ecc5d90a3e1682305c1ed024e066a302c60b0da6181276ac1ed02d53b4e0ef832702b93b4609081e5035e066a767c0f70092129c0514ecd8336067c09785a0838b071436c4ecb83ce0f3c1074ec981ae0bfa763c11105fd18d631a869a9d8b04340df8059016a05542dc8eb69d87071c0e28e669d8316ec36c4ebf8db61b6275ec7bf08611bc604782cb0de135fe6bf82469aeb0c9c6ba873304893aee02c8d71037e072415885f31d6e082a75cc2d907923aba75ac1c71d6a3ade1f083d90db13ad60e285f306020c0c07680b10a193ace28b853a9d6314442c64e29821a38a26d7c2151b0235fc12242499b5e0922757c11106013ab603881f301dd0f561ea86d89d5700f42538ea980fe3a9e6f880a09c53079c7144ea583ea05aa74bc3b3076a0e1474b4ea385b60bfa38fc0710e3d3a8607482069d3f0f3c74ec2d91bcd3a6e317865a9d330d94165873d0ec63a64009827e84671c0c3a982329d330d940ed81869d2f0c441be4e9587920b641804e93874603ba748c2d903ee38fa692c1f71a493a3e2bd87898a2e1e22746c3f1086139460f980711ca13a2e27a8e729d130c941254d2585ce34926d7cdaf086d3a1e39e81889d0b1aac34d4e8386120d9a377c4a7014112fe0af8d330ddd0ace15986d8839304140e484bf01693a063c588269cfb1f0439187010f7e39f273fc3cd0db139f60408e7b801210c273cc2470ebe1efc21a4e778a5605126a4cd49047139d60d281529ce70b9c3384e0182be38040c44e71805208e2737c2191b1e1d8c122827f064a39b61b183ac9cd70d8c0c34e698e0a0202733c5ff0db1399602a8d1c9cc70c941ab4e6187e210e272fc5f3041d39761e583569cb7076408d815e9cb313cc0774e5786c60ee41d64e55820a12f405b4e538da21ea41de4e4187fe1a6a71ac1dd0f81387e17383b49c371cb40af4e1783861b62703c0531a391dce07a8047052e1dca6f9c7cf105937063ad8d3302c936f6359834c86a736840b2434b86961a5c1a94da98496369e6d784389b3f046c0b2471d80e61c72005c09100151dce04587729aef022c70d483580d635da28ac06b1b3d144e28985149067024470346e580da1b923a1c2cb0e850fae03583ea84f3023c13c483181f613f2417c0911c6920ae27085cc90530b3c70f482580da3702411c4d91b51206e0458df2902701d472048098116385a403c6cf1b790206033808080fb019c03e408380ce020a03fc06700fd021603380848b231b342c8458d8d9a16320c3c08d030d091603582448147022c051427b811e09ea0c4c08d0311062e046818a886b01b421a409f8116027a243c091090d10c60368430887301b421c443780da10da124c06b04910936035824c848f01ac123424b80d6092a0b2c06902c90586034816082c701a40b1415d80d20572242c0910909028604580a0895713e425543218d420c8218fc6a1063d0c8e35083228a671a7c29945318d3e14c2297c69f0a5d0c76350831c84ff023c13f44898122122235cc69d0d710d9e36783668b271b342c9458f8d9a163a1b5c6cf06d50da636783688d7b1a7435e452d8d3e14b213ec08f04f9021e03880868f0f206c3c34803905620a23e6c82b0f991db6415876c8e9720ac3a546eb90261baa394c8130e511f064118da68dc7208c37147ab90461f023d4c7ab0f511e563d587948f031eac3c047518f561d42400c80310011fb640187ec8fbf200c3ef47cf90061f3a3a7c8030e9d1a4e41a86928f3f1e7c40447fb8f3e1fea3ebc79f0fad1ece3cf87b28fef201c3fb47e5900e1f92373c8250dcd1ebe41287ae8ea720943a946d190661b42416c8310da120a641486d0901f20bc36846f5905a1b42349c80f0d25006637a80188ddf1bbc00c46eb8dd60062373c6e700311b8e3718018872f0d940ed82cb072d38c60358e309b23046c0348d909bbb01cc6ee4dc78d42371a6a3c0971a8d126604c84988177024c05d40b7812602da67cc07319f1094e039825284b701cc12d425780e6095a12ac07304a909660398258851b025c1464d01812e34020b5c07102d502d604980b48167024c05940b9812602e267bc09519ed067604a819c833702540cd41a1812a0682678c07319e139461738dc49c9f156434d4d6b80e235aa6c1c1e7101b01c46c1477d8efa1dbe406876e99f71b7c67d41cd80e2079c0b541cb839a1b5c0e54d298b0634a2705c07103ce382a3a1c08f03b60d943a181869bdf1b7c1c38cfa9ad701446b54d7583b601ac1938dee8ff307ac2f882088f3b14dc0aa47438e8609fa3ccc5dd0ed3147c2d347438ed21d0a3acc7f90f390f9636986d707c90fae16781db06ca35d41ce875910261e621f1c3eb0daa0f8a3e4c79f0f913936386873d90461cf2725c08b01ea0a5c023809e8eab204c3aa82329c930aec08183009c8f01cc0f3833d02d51c7e0f380ee81a3034438f88070fee171a6a1c0551a85391638f80d09b0b01440378d849c87015468f4e41822213940774e3f822238f627380ee9c37)) (q (ReplayFast.packedGroup 6 0x2e2a847c59d0bb942361678e20a1171de41914bf181422fc2844c5170b723d0a843c6af20b942162488656a10702c4265508187ee12126c4c1d91b1141fe40b87790639400e80186bca0fb038c06a820f20d53b8e00b80071dc541ee0218e2500fd41e63d78702a0ef1c04772cd8d0861360677280a08487360438082430f8141d63bc87a320e70bcc1e04b8f84ba097c5c7506f81ce038c03a807120dd41c603a80710a2e158a837c5630a3e1772429c7af081520f641e8853108541b62c18f9101ce038c03a80710bba1aac28f8562a0d701c4834806f16ed41a660b816d189d37066e0824ca0cf083c1c48208972309745c84f6b87163daa832c779063d214e1208852a05f039406a8300a05b40b481750638b621b6260dc07300de306c60a826716bd30be6178b6504ce308a830c7e11b95417e131825f192d417603a80730c81416e68e802104a5416638387bb0862002403f46e58dca091a823c12d0246073a726c0f703ba069c2c586ef1c9a411a82bc21520ab0b44123505382a2052c2dd853a9cd313f473487d4a0a31ec43e2504f8c663f12826c0eb01b6083a825c4b920930ff424c50478232069c0c450459ad2094a7c1c365052641140c3800500263e0a822c7451b261dac3898279000e027a682c3851a09410e2c5818a873b078c169839c9f070b047c14d9f83b2367a820c06903c21c8281fc5210d3540f62ce8564a0770b24126503983be0592245c5af0916176281bc42d206b017c30d50338afe180c7c8850aa0630e2c0e88edb02420ec27b6c3811ed940be41d884d02862102816d02d10be04fc435502d827604e4455402f80e6095401780ee8fcf1f9c0d5502b87021b62814c517204f1acc34d50258dbe34e27f6c6890d163fb2811c1e91ef940860e881cf00b202da6a3c65d1a8e195a80fc491099140761408658a0371acc2ae44c78da612342634df39be612aa80cc38b01620ae280bc417084e00e280ac05d01753fee3508ffaa0271b746945011888619026bfcd7f0101315662a8ca5064e32fa807c64f0c2940362c186c89eff3dfc2f1500b8b021b22804cdd10d71401e32186168cbf19c432f5005894e12745f95003902e1de46e55001863e1e044108d5a9fff161429d4ffd860e04e418f4ff3860e0c7a6e4c389012602547f944838b663722240c48109061ba27fdcd2d1b8d3fe63bc8dc69fef1a746ec8ff58c961ae27f9c5b70406074278fc69d0ad620b437a87df1e3d3fc62b68fef8a2214ba7f6c52f1fd70c7c3f0c7810fc13fa600e802f04713f9e40786fb0d01202e405880e9fcb0ae406f80d306013f8e36788029fc31a9c7f04bf9987e069c5fc4fcf8f023f3a7f0c32d1ab61bfe37f88209fbf026404b865c9fbb0c246af4fdb813202543b44fd9807a01fc6f888088f071a9c18783910f053f5e01680dd02d51bf637e852e8d931aac3644fd58df6203a793cf270de93f4e7a5852c9fa31b5c1f64fcf90421ae27e6c2dd044a09527e5c2d71f893f2602e80b69f8f08a434d4fc5843e09527e1cf4d071602d27e0c4d707ee10e471784889f7f044428642fb821a0f6c17d4fbd89b60fdc31584389f7718ac21b4fb984de32e27dbc2cf03c636d27dac5e10b953ece08182a7016d3ec60f7837303353ebe0868fad83d203ba7d5c10d1f5307ac0774fa785aa0bfa7d2c2d505463e8e110828c9f4314442c74f9180e23e427cfc49f093a2eca7c9cf9306bd3e761788d0a9f371a0c7ccc6fb10393e4e35581e91f253e5e5dd817117413e4e10785810db63e4a7cac6db0d5616047c9c3570d913e4603a855e9f1f043c0808bb89f1b1344770cee1086d398e1e58e629f1700f424f80a09f13162c2424f8385263e0a7c3c05f02a13e16386809e9f07027c38a8dea9f0337c404f4f7f900220b273bc04d1ced3df604b82df01dd3dee2958572828b14ac0a2807e8e4f045c08d8ba2828b1c9c0a246e78dce1c0a6c3c0691b0d3de603180389eef1ac434d40ab85f20e1c05582b89eeb0b0410b829104f53dce26f862108713dc60f7837305be0eb2181c103016d0bf618180d905f93dbe6a787a49c2f385c1f34f6d873e0c441bb4f6b8b7a02c40ea4f6985b20eda7b2cf6507d93d9e27a8d129ecb3a443064f638dba1b627b0c5b30a753d7e090819a829f055400f814e9ebb108430a4f5b8db63d663298d289eaf108c32986149eab0b7c1da4f538a3214ea6a3c2e11a8d3d46082850c9e9f203c37d86849e9b041405b4f4b8fbe20b27a4c5ad0a3214f26e4c5171b913d1e28c85409e8b198437a4ef78cc23bda7a1c4290a813d0635985669e7f1acc1a74f3d88463cee28b853e9e731b7c3014f378a2e14f279ac4290c353cce2e785a28f1f1e3c6a78dca8c3b101c30e4f31850a34fa797c20307cd3cb62d784910b413cae3a7882c9e53108c30a47eb8fd63c9e3ee852e9e4b1a441b54f238842132a790c2df07651ffe3fe87ff0fb63c7e40c852f0d12356a78ec4f90cc212b278ccf19063d3c6e24780389e331a2c6ad4f17832a3c5628f85a29e270e0c36c4f119bc20ef2787c20103f603ba14ec2f105393c360a181ac9e170e3c1de4f098f161d22783c2850cb13c1636886871ab53c0e41383090f160daa780cdd90d6d3bfe6ab8ef09dfb0a141bb4efb86120daa77bc09101163bda77ccdd91ab53bde27c84ac9deb) (ReplayFast.packedGroup 6 0x1432908c521087a1012809c6532025483e1778682a41b35f43db520b85e2202a2c7cd570b1d482609f8950a3ef47dc903c05d03a548161178a18a407405c30a518b860a462a900c33706ed3d561be8f5506f147fe1788682a0231abc80851fd85ca094a8fdc44308f538662b791b08dc71b8c70c51f9888643528fbc1cf03a6040405b51d3873e474a8fac5510d3547ce3448fd29e0b3c143c0831d0d1e1a2c77c51f18d4e1a9455e51278b7a02bc8934a1b8c96191450d51ef964e15c44a7429b85de0a6a8f6c3070d4e0caa8f5c6e11a0947a63528a9e804b025401291dca3cf47641bb51e5821e359a8f1c6a70d4a2b228f0c4f90d01477e0f481ce9bb31a746ec51dd86f20dec04b91d8a3b7025404b837aa3b30c5c18c80389abf1a846af51d7839e074c080820e9e0b208478251d58d12164a88cd1190b1d474e35990fca3a30c1418e51cf828606a28e6c22f234546d636691b4a397200c3d183c0895b13e404e84aca25b44b4343868f200147268a586bca38f1a3c18f512d8d3a44b28e2c69d1df13c0634e8f009ba7374c6ad51c3862240a28c1c1331fe544b68c186f50d1644b28e0d1830d4a270a8dfc31107520dda8dec3110d5a1a6a6b3c5bd1acd3c7e0a18f1ea37704fc29751b9827e45ea8dbc781236546d62888fd2a3671a2c18e51b1827e458a8d7c101016546b609d892e9fd73fac29951ab8d4a298a8d4c51f2035167e2cf869a9fa71a7c7e9507fa0fe33d28d3c6af088615728d2c05b0175468e183831ca21716c41c2910aa137426c36851a18a1e406a8cfc38106220e7c1bc519d8ad6466e0a19162a333016c05a5197860e462a8cac2e90569464e2b591639fda458a8c8c5692035463e28f8f40a31b1a44298518b845a0c728c4c1791e29461e3bf87810fbe1b443468530a30b446429851838d423be28c0c47300ae11ea8bfcd3f06ee07bc0ce507f860e41fa8bec6af0d3543ee87d855ea2f7452c6ad517981d60ed26aacd550b253d8e1c38f62a2ef060c77d517583de0eca8b9c307064145c628380eea2df148401c4df59bea356a35dc13f0d7545b63678fdd8d423f728b5cd031de145a6210900ea2cf101c30a516583da049c0ce51639ab6446e40b87790fb6446a8b0c6910a5d457e116915d880e186a8add07f0d79456640186f5102e353c10e86b8a2af050c191464d8c9a18527a5cf4b0a61455635585830ab9454e6a78322a2a3347423a514f828604fc48c514d880600d43558567207e0c440b5514ba116205a8a4c0390632451e291869aa243448429851458a4604c28a1cff31edf3dbc1e04de18782378435c514183ca0fa289fc56b0a6544f617c82bca27703a41074d4b9a961af26b0cefb1ac2371a89cc5e70cfa0f0289bc5050b0e180a89ac4210c3544ce7888cf4a26310ac897c2370c3544b66a7831ea2571a7434f8a94a253079407751278856132a892c2d50601448e2b4853322431f84191511f88d6114c31f511d8242054a106c1e50419446e29791198d220c7a781c6cf1e0537666ec86bca22f15ac2b6892c9cd303ec73450318b6e40c27c1c2c51f051bc60ed86f0a0b303ec82c4fb780d63eda7dac4d31f693e3607d8f8c9dbf078476f4d75859e35d2765c10d1d9542a602390a8a0870774821501f8b5e407a7ddc4df1f751bbe07b86ee9f5f0b647d74eab81ee3aaa13cc2cb04f1445626b882e9057078c4154825859a2092411c06d1045206e01e881a9fff16cc7ff510d8b624432242c4cf0909423e0f8908ea17b07c485e50838b7a420a889c2db1a3144460fb8e1e9f8704147e14f178b623c5a76ac1271da920260798808a0171b6c80541c980b20722680c2dd1a01443e31586e4a21b06542d2510b832a44262d1869906f93ace2bd8eb2a20f02340478efaa20b13d4881c2e101dd440636688fea1ff087c12950fd86220d3287dd01b1b0543e616b8258a1ef087c12b50f589321972879c6851f321af2878c0f90dc943be34c8350a1db1c0403f4f9387963e4a875c3f1086943a608280b88dcb3b8c372503b843240ea873c05f02a52fe65fc8c6ca1cb1ac431d4f81807a3e02871c73302c5438610a82cf04893b6607f8ed88a3314642d14f5f83e23d7a242c3f3093a121286fc3b7076a0e041be4f8181e63e0403e50dd825e167c1d84dab83ce04046d5508f89da423a6bcc1271af1436e2478656a1b3008c1fe9052a1af047c19a816aa1ab1abc31d50d383e60ed2868c2850569433e16b8254a19b129c02480f709a20fc474687b71b661ebc3ea840b0ada13f2865c08d0236076437450c99b6610c2863c209204a081a82ac62b20a943162de81d48eab1d5438850c3836202d2860c5110a5942fe0998482a17b16740ce50bb864a3dc285cc69906a942de08b815ea16b07840af50b39bc21af2858c5f9204939c600d8e70a15f0aac05950ad8b763cda726c04d1c9942ae3578566a1530a5c05150a78b8e42963fd8736a1470e1436c50a18f6e427e3e1848687ab0f741ea509d870a067284dc7810645172e39b87fb0b95426634c86970acd358e35c8d63063d425e07c826305861f046c38701000a01f284ac219106936661648d989b5f097c6d750938a2e3d825cfc28d0cb92d765cf84a316b942460ca831106f10876345831e8437087410d869297231eec6d98d331b6a00340af4b8b9722))) (q (q (ReplayFast.packedGroup 6 0x15ac49a523f98a248f60b68b78a477100c24c5239972e331c1318cb4a2571a848955237a0de3e4291ac2e304a948ce24b8656923b0d9448e5231831e168a916c6b1212e1a6a915c03f00fd0a8633282a0a3d327c44fd83911405417e1178d6093ab27545bf905f1921475e176829884e308bc138519186a204ac34d515b83ee157a8a8c0d901ae0eca884c3350ac543ae3599146a1a719746fc86169df31a748f18ef8a12f0c4c84b4db180e603946d84e5580ba3952818c51f0809275681889d4823b047432c5097862a00e282ec2e504a9411e0359096a06309a412e8b869eef38f42af4f63973233241318cb89e67405c791c6b30a460c5434d453d8b76147401c81470a793c0e5748dc7152d3a4e80d8cbd8d661a641a64c658d423c0a5c6c39112752756652905f17191d0e03081508d7f16dc75f46a98cc22b5a341c123024a1a6a340c5bd1e45189e0f483b28c031afc6528267171914862de84c8880b16c42d0430d8a421012159c309060e2a9a08ec2b30c2e08d430a80630cba0ff408e84ef01320e2c18685b10c4e1b6437086010ce20394074803903261aac34d812323ad18062d886a90cde417434d80390246411c09681d30b4607ac776430d87fa13bc04c838b0932412c2de901905b60c0406a810d00723dac09081d085671804309900f0cba13bc338811d0cba13bc333838b01d20b6c17282e7056616c436c86530dc10ace1c582b9203219740de84990bba00d420186810cba40642b2838b0572190c329822d0dc20acc2dd830d18ca1a0c18290268d0746448ad430d98ca29cc541830d0d051a061d882350c860c6c34d86a30d56406411686e1056616ec3408c650d72205c3bc8dc723462aaa340c3590d022a0c186c2f313c5047632e84ef013206f43008235046e1d0c08e89d50c2a0ff424c830d0d6219bc82e8cbc861b18541fe84ef0932189c2db830c93ab197427786010c26275480786709b6301c407183b30695330633086d0997b16dc1c58f0f007232f40c980a703a132f62db80ef031e174c01c8b4f8a4e168a341c81d0df6340c34149d58cba13bc1c585b70db2180430981bd0e86047411b823501ca03a45a789d498cb2cd4366922c93ab126401a856508060ec47ff89d4969f16dc04c84970072064c2938f3294e747a435c49d58b6e15fc80d85f7242d1d0e058901909220b6c18080d7040240c2300c38b05760ad40538730823b06f41c585b70db23afc32e84ef01320a3c11a8237023a18541fe84990c02189e27780990d2a149c01c80e520ba19c2300c6010cde1abc31346bf84ca09bc5c346278b6e1a6c82e831b1e1e411a08ec4ef0132047424b86270a4e00e407290d28c4f125c2db84ef01321804337862d0d360c6c82380271e1d18062db84ef061b026433880e50072064c799411d8c26190c1ac822d075e13bc33381a50aca126401a840306361a6c351862d21ee19c4689857f01b203a47ff83b10c0233045a88cc3197a2d3c6528cbf18ca1a0410c82790e861d9c1868119023a36cc19090eb0eee189c3494681997a329465f8c6506ca29cc4ea824114b518062db915109ee18040e781330d7e1b3434083230f02208435c922c8d0348cc35c881d0df61a04681c661151d1afe59a86b9102e20743bc86fb0d0219841918a868c9b19847fb41bd87160a1432c8e93037a06542d8910906f60b9c0fb8e96837b0a1432c865d09de48ac24c83fd0c2a00ac04c864d0c9e0e2c3388e7301b206f41bd464d9a063a4c14286590cba13bc915849908060ff430a8f770aca0e2c36c92310dc21a5c32686bf0ce203a46d84d03a4563d8c142865d0cb213bc24c83fd080618541c585b71d7e11fc2bf8d02a45b2cac5908b1114461a7c33082f31015340e2db853b245a0dec0bc8d03166948ce54082f313c1340e3668b2b16421a7c77886611a0548ae74982850cba026432c838b016216f48989019091e0aec16d8235060203540868039032207427b1c2850cb21974277849908060ff430a8f7707163d8c01a85650afe48aa918c38b1a7e0ddc0c68e1ea45b193c739522b8c9e39cc1bb869724513dde142838b06223ddc73983769ec70a1432e865909de12641fe8615080600ac2b28f6301b2434e32786709ec71ad474982850cb2197427780990dc23c4c0de8d3f0d2e1ad41c586e11e2606f41bd82e71a4a434c2b341bd871606340de80ef05b60ae2749c2850cb219742778099245648b434b92311d260a1432e865909de48ac1c58f6d0132126401583a106f6063407782f7057206f40d88f6306ba0f8a749c2850cba1964277922b245a1a5c04c91312032123c8ec8e931a2548c6915838b032a16c4884837b1a4a3a2c749c64f20b90e861d08e92a45f16dc812522d81320e2c69f8377031a06541d080ef0056126468283d1203148ae1c580a705f20ae231ec6af0c7948a62b18ea50ab9460623d91811a393e0614b8f80a44f036406b83b49abb173c78b46518d521b6c2c386508a03142428080ee883310646ae47d98fb214ba912c57b1e6d488e290917ca443379427e521f8f561c3290ec7e10a61163e2c78776a43702bc86252198266357a8b0c56d027e1bd46af87dd22c11b2e2c186caa2e313fc8b84e5980ea3962806c3572019485e0e781d100b20542822c2e52089485630a80630471484e087820f01d6) (ReplayFast.packedGroup 6 0xa7a25bc4b70b2a4bca8c6c143231a357a9acc51722f94d5e2258614a6ab13e42f353538286357a9a8c13922594a0e2dc84292505472e34e91caa69f108c759524f81c2037404c8095249d497604980970daa0aea7cec26704de308a62cc38124b9304e3318f9c895f02742574bd397a631640d38c12991f099c137826d191d4d36388934b9b664aea32fc0e101be026404b865ea693145c2bc85629c6f025c04a838106f5208e4118e372085066601a828506323c1c32e8d3f09de066424c512f885a44ba868c285070643449a3c2bb020602d29a2c2351e69202e34e864510154d0e1738658a68313bc739533f8b823cb299ec1e91e7d4cee0d28d80a6730f2c88853378d4e3f3c8d152efa5de01fa99acd8d0fc54cce71c92baa663080c303532f850a3db2996c5c10ab94cae71c8082a653177c28653279b1a1eb268ac4d11a2a4aea992c4bd1dcd360607b92bb093e3602991c1df216d4c8608682bca5e303ec3ae4f1184424b2a592c6a71e21252e59285711295254e2b5856f12a54ac64db813f1301375e02692b084e3375c1385195872233cc1dd827723294a7602c80baa50f1b3437a5259820e0822875d0eb0071443627a9286995312448864c9b83e2496264ac51f24752e2e120929c970732545c58b82992b3254131825f1935325664a826919510bd6978826905e94c7e2d585b703394c7636b82b8a5a716ec969505187e6121c828840ca4f7014493d453b8a2e3cdc29d931b80c2350298cc4830b6615e4030853a8b3f167c1be53178d4e3fd262dcc5b17a94c5609081250b454c4e2dd8540a623025c170928a84970b3c1254da98c4a0b3c6d4510f89be443a987c3db0e614c3602183f309463894985c0f30101325e64b8ca11992097465c4c97992e09ac1308ca4992f325c1328c90a61316e42a153078c06043c30353058d3e200a7cccbb317522ed426f821507e24a4262dc1a718b51a167cc86848eab011c14b875521514bc602092f0a60709bc042530184b2095419f8d68a5ff00f404f52fd8236062297dc38903a14be67e3828ca5ef13b42ce9048a5eb1624979c4ed20911dd6112863104a90bd63ba82f4a5e309a403e52ef8e0e1f942b952ed807a01fa1b4c30f06d14bae0f8819aa5d341ac41d4bff89aa137c5ff52e78f661c5a972c38b0d7d4b8e08381e7041d4b8636d860ca5bf089416e8252a5bb43fc02a80d91a394b6e083820e9ddf3bbc21c8011002e20d296cc2db1c2a344a197c06900d60cba774c4911dd14b5e172825892e34a8c4b852938db64a4a365c6ab0d9529262768498924b1a6434b856092472924492856b1245249e5268a530ada249a524c5710ade292296ac5c703121cfc3f952d38a3a14ea968c4970b414b3e2918562a59b18dc23c52cb80c649127a8c4b51ea14a3e36d928e99bf18ac3118cdea1e30b0c87852c99c7a13942ae4da383ca02540878da2a58f082410385b51d6d07160e381c49b1707a46c552c5836e0672708c0671c214b0e0f090b6a583137474652bf89a23a3295ec09705ba03ba95dc4d725730fdc2184ea989463aa295bc1272179051601f8144a56b0f4c1e386d8a56707840b252b187e214ac20552af820a138c25a80b50046126228cc5ad0a31335e65a832719ad4ab607c8080a5571ec42064df38cc237ca954c0fd07814a9e1c28378a54b137c10a9290a547050c7f952a186120da294fc5711ab14a76187832aa537038c013902b0db20e240cd51b1a3623e4607380e30af63e442ee84231ea546c68d888569ba715ac6e951b192024a6c8d88f910b821a8c2b88dd2a5371aac48451b18d56242445b85690d664a6c46091b110854a6e18388f30d4615a46ad88170ef20c7c09f8856a0e315ec8384f999f321ae2373c6e701011bf637e86b69dfb0e0c77e52998846186a94bc423201d4a5631b905ca26f16d489b505989a24162949c6ab251d14860588520a1a30e0c86850a981ea42a2932c5ab24c92d3e2d88b4e9ea716b47a950d988064362121c06b04851206048848087370b4c1cd4dcf8d3a373a6cec0691b39385e1c48e169d6b041475a4e6f859239ba5c8c0691721012e02583f10a56103a948c62b1b4e41526c4c08d1b113dbe7b78dca85f30be417b80eea51f1604363528d8286372a945c10f1b894a266b28d519aa2372a788cf110d71356609c90008a5f144409d852f1ab23592943c2db1f5530e661c8b9702da315a89ec0a722794a1692682fea507024c04c84c8a503025404c85a6a1d7425c875527f86761a6a93ec6991e7d3a5e34a8697026100961c28095012e037406f8e97004949ee07f80b6a4f3107430a4f8381ea3e0a202c5b1080949de0fb83b2880b10142d385d903e203ba93ac6b10c8149ce11a8616a4e307941d8526f83aa07440908f86a4db0c541d8526b807206448ee52698d6640fa58ac5711629499e2e792650366181a932c5cf1e2941a68348b76a4c71b3c53a52618d9a1b3c57751478d5e451a92fc1e922a2083a92ec095012e0df292dc6d503a9491604c9244a4b307dc1bc525786c20d3292ac39114cd494e84b9250969f064c5a752518a3e409a927c7990b49493616a82db0cb1492e16a828ca1a7185c869924980c61852377c0490ddd48561119214a48f467c1ae4eeb80663baa922c3fd0071490e24c84ed0abd48fe91f8c18a483)) (q (ReplayFast.packedGroup 6 0x9660eb80e916aa345c7e282551f9a09645d393a117560c94134938b1782023c1668bad17424ee47578bb9174a395c07d81e50e4e367268bcd17275f4e9c5d04d179a2e2efc3188bc10c662ed426f93af16aa035c0748253043e2e9c1348bad06024ee65aa8baf04d22eb49dbc3db17494ebe5da861f03ae0c949d74d1796aa035c074826f175e2eb468b8ba4a7634ec49dacbbd276707ac5d253b1a52a2ed4074825309ba4ec40b48ba0a2b707cc8ad491d86fe24729d0cba704da09a45df93a117594ec60eb80e904aa094c94a861f064a2ed49d7c163275b1cdc3df8436a7571fdc3dd53a99f2e4e9e0f38ba4a7472e940f393a317414e9626f84e1176a151c5de439b87362eb29d1cba5175e055c7cb93a3177e03a468c8bad0cee11ac5dc53a381ae03a433a8d1717594e8606b80e90c623a8c1808fcd1a3d4e7e0088bab0872187c7e6537f8c262eca9bcd2df011e2eaa9bbc2a305fd1c7608d808d03ae03a438e5375864a094a73cc0751fbe03bc16c8e78a65718849958436a6d703ec7084f99a7322eb2709c61f1c253dde01d8ba49c170b5c7e5825927162e9a412c10d0e3d1dd626783f3090d09ae3ea8db31d1908c632a8baa807700ec5df8231176a09ac4128bbb26ee2ee42318e430c3109ae3ba823104c200ec5df8fdf00de390c5d3826b26f22eb45dc82d708da3dda3bac26126e6382a118c77504622f0401d8bbf26d609841188f99178108c6130823125294dae27293678ce62ee27ccc03b177e3f7c0838e271cf319d45d6477584c203a4118844304a909865d4803b177e041c3ba8bc11cf22eb46a18d1d174e015c13086731f32115c5dc4e7980764daa3bacba900762efc3ba8bad1cf22ed422b867f177139e601d8bbf04ca20945dd93771772118c5d983f10c4a0b0c7218ba7042a39e2412c03b177e11b47218bb908b62e9c9ba8bb48eeb0b6c0839381060100ee22e8bb5104a2f049cf803b09a24d9201dc46917664d9c5d4882517821dd4746803b0f7a2e846bd8e0b064a390c9d08ba6a6eb4dfc9bb9374a7430854122825d273f2ebc8898bac849b077c03483271b8236d46cd8dbf002609326e0c00d001e37029cec2bf05ae0b645d48bb104320c9c12687331b3d4e6e13b866f0cb10d165d0834517614e660868ba49caf13442698bb50aaa2ef26f5c16b17410bd6160829105ea395c6f54ed783c207745d08ba31dae2e9267ccd8d26da33e46788bb5272f187c21b5395975e36545d35393802a005c0af8733048d4e463dd87bd1a6635ec0af8013048d4e3e037810901dd4e3604782cb1b694e2e12f8baf067a2ea27bcce411ef14e265d7833d17414e1e33f8bbe8eeb0afc16082c3058e2eac5d4877517814e1633b8baca707041c7c78b5504d2432e020937a9a3f0e1c15d475387922eba118c21f08ba114430c403ba6ce2ea4161806d08d22ecc1f88baf1c86347c5d3803b08de085412e8bb909a203f495f90cb0f6e1ef45d187650ea635ec1228325064e2ec411883cb1ee22eaa9b3c82517820b9431882550042347a412c667104a2e849c1936717594e0e2348bb309be3a343de8d7b1a862e9c9c282d727054e165d482d10c5608541268baf064e0f6c74e8bb0904b4d945e0810708d2079c2178bff175a350c68f8ba7003a209407693839bce4e061ed8bae904b01bc7138e2d17523e644128baaa6ff0fc42688431009e4dfa9bcc26d04d62d549bc8baca6ff1efc385937b16aa4de49bec67f17594dee07d8080a6f32ebc9bc82db020e345a9bcc67317814dde321842f09ee15a423980571a3d4dd65dd846717654dce19e8baea6e3137c21b536f8106099c1368ba921fe2e9a9b6c337175d42560479094a6d719d45df536984ca098c5df8b5526cf19dc9b2c46f17714d8e31584df1b6636fc9b0c439002e41527c9c0fd05a2098c887491b8c4635fc48d4e219742155c5de4d799af22eba6bfc003001e35fa6d3cba11f2e3882642cb8d175d316e1348ba6989f36cc21b4b8d974a07340938b8d17462eb40ee81db177a2ec41e58f9322223e3c5ffc67717812e3676a8ba303b62e945d8810d1f2520964128bbf04c2350c5d3482588d22ecc22e846f176a2ffc31583f11b4e20941928e0b17491e3e31583f109be10e2118c217052208c46f5878f254118b6316869a922b0e2c05381d49227244c48a856b122d2c3e5828ad5161614bc4d54af798b6305a564cb0f15ee0e4456445558a9e15546b4493192622e344a04b77990a2ddc0b88c4e980f05c40b98c06970b0e0c5c249a98ad629f42b58143134d249e58189a902862a02491c923124d4d7e3f5894e8ab7156c34d535da12e3cfa927c6b30ac148c62d89230a35b16f42614c41a35a31042518bb8a35b129c24e8bb6a13f0d9413f4fd987e23dca7cec0f31fb13d8e84f87d29a7f01840a9491b85a2099c38c490d9236247c0a1890c99433f347e582ba991f0d8479f4c2f9b0e2e44613c01508612e665bf8ca11972097c5cc4b7f984e099c1308b7e984f32441368b86970b34fc0f783768c0318047b147eba29e46b44c1458d8a221fac2c64b7d8bba493c0774b6b985e2df45b58263184d2e0e096819a96fb3e741328b6296f72e0c5c28c8f16f62e0c5c28c8f16f94d6e55f8ae907222c122bec6ab0afa1b1a5c2cb8304d609b41308b8496f709945bd45958cca) (ReplayFast.packedGroup 6 0x2ea46b98bb909ca2ed43158a148f934da45d68eb9175d1d4e7da8bb10ea62ebc19c8b8c8ea7133406d8fb51762362c5d4806b024e2e8c04687470e4236d43918d7b1b661f244178bc121c213ac5da862b22e2005c82a9369175a1d4c1805171899a10e2870c127174602343a384cd1b162ea403587230f92195c417c4cd09e613d42778bb5177a20bc5db4fb59b162ea40358127174602343a381db1f6a410c87084cd09e613d42778723176a2ef45db87c9105f162c41750e1825604a48be90e0a1f31d9413f50e383ea09941338bad271e2d52870c6711f69410e013802d03ea03c46b980ef09d22ee27dac1271746362c5d48027005a07d45e08fb501e235cc0778bb909ca139c2718bb5177a2edc2c58fbd275620aa7dacbc1024e2e8c0ed8d8b175201ac04687471a8a39146da87f71b663ed47ddcfbb17693ed60938ba303b6009c01681f50aae15345de8bbb10563ed42c4858b17722edc8b885649a8b04a409384e109be2ef46a28bb49b174dcc6c546398c721a6a7dbcf8f17491d1e7918747057e362e01982528e8f2ea41678bb105862eb40168747004e3ebc5d2474797520b0c5d682cf17620afc3a38d8b17491d1e1688bc109de2edc2798bb507ee13d45de82c917560b3c5d880cf022a0d8c1b98ba30b16410c3a387c909113d9e7cb8baf174a0ce472e4d1383c62e3419c8bb08ff717842698d730fae1fec27e849b0aca16246bc85c684632d542f084d31ae608c45d68d13177e113c5d9875d1af21c0438587f10fae171c418858909361592689c4eb0ce6344a118c23117663d8e227938684632d5403384d31ae61d747b18705176235e433b938d04622f026bcc1e103ba078c5d08ba31af22ec27b1c4eb0cee39cc5e04e1380ce17842698d730f821f444188e13093615942c480d09d8f089432c4c4189aa13dc5db8c411c260fcc7b144db89aa137c26d8bb9176a2edc04c88129d3b13541698db49c532ec40f18bbd174a04347144e5f80d62eac0478bb10e021c143e08fb7177a2ebc714cbb103be2e840ed8ba3024e2e940fa8b8d07b638a419a820f03660ddc2e783b084930b541244e4784c64ab2709cd7309ee2edc62084cf09f9371616d8dc4855b0ab472f4d198cce2ebc68c82d50cb11ee63dc81e317622e943a98e9c9c17391c5d747b99ae6137c03682cd011e39143e087231a661c043df8e130f7218ac5d48fcb21f22e9c19280410102382c5d08c2725651ee604782cd09be01b46b987b89c2701b46b987230f7e384a650c2cd04f51c9e30f872717520b5c18082ff17230e1c65047278c3e18ac7b38bc08e332e44218424b864e438c12542fb9af640ea12cc75d176507d60fa8bb904b2134c9da425984b22e92130d37f174d09660fa8bb91ae60bec12c8ba903ae09840f381e503d22d545d08ba30e4e2ec404682cf064e1c646ce8263175e4e8c5d69113178135ce07d8d9085f70bec6c8491d9ec613f217dc2fb04b24a545d442fb85f62ed412c8ba91d8e4ea48708bb3089e2efc133891d000635ca870d3a904b22ea403581d700861d746b9870104821cb43e0808d001a2e8c0ae81ed17413b1e17d8bb504b22ea40eb8459089a2efc5d9826720b6010c5e08e111b53023c048909f17550e6e0218bb285f74ebc5d281f51772134412c8ba904c207940f48b5517462ec407d882883eb364417d93af03ea2efc1cd846b27510e6e12c8ba9064e075c0b18259175203a439a8d7b0736098c5d68baf1aeb34645d24d139a262f021cdc25917520c9c0eb80e9211a438471880f9174e2eac5d6824985463b1a0fac2591752099c5d281e703ca07a45d08ba317620c9c0fa839b1aea34cc0038707010507d612c8ba903ea2e940f38ba103d22ec4124930f1769092619382670c4a36a400b8248a52b0b3c17dc2fb1761247612c8ba904ce4ecc5de80850e021c143968fb7123a2ec26b9d3a904b22ea403581d71ae602345d181ed03de4a5282dc26705a2246a0fac2591752099c0fa8bc1018a4ecc5de84dd176a416c3808085261f114c9d441f5818a033c12c8ba903ae13849d28bbd03ea07dc94acda71761427e32a8bb6a0b71d8c17d8bb1276a031406782591752075c26c8bb708a6369c0f68ba30caa2eac10c909e9caf03e46c8cba500762d5248ec1d703e607bc72b8ba08737079c0f28ba11b222e8a17dc1e9174909669d38f7704b10a46319825484b309645e08ba116aa4e8c1cd4259974203a412c8253064a2e945d781e503d607a45d18727177a2ec417d92b284b3087c1128bab044e096406b8ba503ca07a45d1837f17622ebc1b2930f05211c7607d84d31c210a465d58ba7175a0adc14889c885f71cbc39b87650f7e1c74109821f044a2e9c5d58279051e0a4417d8bac8e3b095494a861f176a137421b439b974a07a45d881eb177a07945d180e9123a094c9d883251782364427082d30e6a1c743ac80f9073524765d281e9176207945d18259044e089448e8baa9caf1c9c0af425981ae03a49c5825920b6395c9c4538b9cae2e8406b80e927162d5468e802126e6094a9c5ce57174203a49d18bc1175e4e8419e90fe9caf03a472b83251eee2d5412c93a317822e949d081e503d6087c7e28727177a4a5430f8bb5256613749d64e5781ae03a41298021043e395c68e8b5527464e845e04e579eee096268bc4df1781)))) (q (q (q (ReplayFast.packedGroup 6 0x42ac12b433982562e8419c83270b522ec219cc339175a05845da839b178218ac291812b174207843a38115072e37046cd45a986722eb40b08bb507362f04315852303ea0c946c58bae8a4704ac5d0811505aa0b645d58bb1064e285495943ad849a2ec45d783c91bcd0e6e19c8bad02562e840f0818b17461d1c08a81f505b6410c6d48d9b064a0c9c5d28bb1079e04341d68191040d0ce619c8d90869f18ac9b48eee8673395c0958ba103c205845da874704c63bbc315862517822efc6d4812b17421d1c0f08baf022a361c6cd8f97064a0c9c5d28bb107961b120c5c02d07362eb40c5802703ea395c1a780ef02c22ed419c83b789a23eda19cc339176200b41cd8bad0316009c0fa812b02f200d400f8523064a0edc8ec91448a4702340958ba103b20e6c5d68e571d210ce61cd833917590e6e1cd8bc1004e00b40fa82db20861d641a7c39b178204ac5d081d9011a05845da80690e8e13342778723176e1efc95c43398316395c1a78ba902562e844148161176a009c01681f51cc5062e72b839b17820d3c5d4812b02f23a5c5d081d902c22ed43a3811503ea0b9c1708bb117560c9c1b283391d72062c26e84d10b122ef45dc8dc30a4617b21cdc34f175204ac5d081d902c22ed43a3862b09be0e6c31d8bad1cae18d42d48b55064e35145d8463b873605845da834f175218ac0958ba105aa4e745d5439b82c22ed41a78ba90c5604ac5d08115004e00b40fa839b0c7603c46b98e57072e03bc5dc8bad064e139c2718bb1175e2ef45db83c91cda208a31dc161176a137c1a78ba90c5604ac5d081d9011a01a43a387210e4635ec3df863b175a4da49b0463b82562e841a78ba90b522ebc1938bb1073607d46c545a982c23b4c5da439b82c22ed426f834f175218ac0958ba103b202343a38115064a366c1cbc161176a04ac5d08115004e00b40fa80f11ae603bc5dc84e709c62ef476f8bb6869f00cc1a783971cae433c5d6439782f20d3c1cb803307363ae21cbc161176a04ac01984df17820b941cb825a869f00cc1a782e326da094a1a7c12b02f23a5c01985a91ae6395c5dc8bad1bba0b5c7578315276e0d3a2d4c5a9177e18c431d8161176a2f04769c4df1d7304ac5d0808d03b23a4608a87471b3518ee1928b8c8b5305e40b08bb50256009c01681f50c8618ec17285a91cc713342688fb701dd16a6095816102f2190c31d82e520862e840ec808d00d21d1c7228d330b52367a31dce970c75393e2728bb89b170f241da4d4585b20b7c5d68bab1cae098c84a4161888605825c6d2df0cb10d4e0958ba1004e00b40fa8e9102222ec471383271751096633b8e8b178105860b0832502562e845d78ba504b22ea41938e6317610d261b98baa84b300cc12b416182562e843a3811502c2133427884eb09ca2ef45db8bb903c202446b98d9a82c304ac0b08d330e0e3ddc5aa825917520d4c5d687451f2e113422c834917651d1672b875d26062e321a9c03303ea0d4c16b874484b33ddc5aa81611a661c1c39a8d7b0e8e346412c8bad018a0d4a12cc12b0e8e20bc1338bbf08b2113c7cb8258905f20bc0404d1984c6391c417c007048905860958ba1105e07845de8ba500762d540958ba1022a151c7cb8160905f04ac5d0811502c914561338d7f0a290d4e0958ba100d21d1c08a882f05b60b5c16c82d517822ea45d88bab03be023c1a98db51ae62ee42298455177e188c81d8d7b08ae1cd45aa8f971da52856399903a905f009c01681f50eb34e64077474589b62f0431b82548b5300cc9ba455b8e8e04540198d9b07370c9412b4397862a45121a4cedd177d0ce63a287590ed61d046df8219064e09e412282ed072d04ae094812b0672156c5da4339867216a45e082e517520b845d5874705b62eb4035812717460b9c5d883651cae04a41a4808d025604541cd818b1b26391426e8e4f17790e6e00f833901b216a45e082e517520b6c5d687471a3a2d540358e570692049c5d1808d0b1220bc3818df709ae13445db8bb91c8e34341cd482f867216a45e082e7024e0b845d18bb117560d94172882e8b5316a450a482f975208643a390f88b5316a45d48baf025204ac019833d22fa095a2d4d3691cae16a45de84e1105e0d240358127174602343a38db51b661c846bd8d19176a18ac9b04d198692049c5d1808d0e8e384482d8043171b2efc2278bb28b53351472b85a8905f2d5431ac6750cee4d945df45a9869201ac0938ba3011a1d1c6da855726c62ed21a4c33901da03640938ba30e8e009c01680c103ba076c5de8ba51762349401d8faf05c62f045aa8bad1752098c2ab910f17690ce619c8bb5025604a42ad433986922f0419c802d004e07d42d480ef1b162ea43a38ba501e200ec8878b54869316a433881f5024e04a40958fb517620d245db861f0c6a20bc5da43498caa0d2434d482f867200b401381f50b5203bc0788d8b17521d1c26b8ba500761b945aa47c99c8a1fdc2e64339805a009c0fa85a901de3ed45d88d8b17521f245e09369175a2ebc19c83c9244d1f260168d8b175216a48718bbf025604a4316867086930d2486f475389d613cc32b45a98ea63ed45d88d8b1752049c0958d7320862ee45e084e709c616a43e4882f16aa03e450acbad1a322e92417cba31ae62ee42718bb709ce2ef42c584e5178220bc237863e905f) (ReplayFast.packedGroup 6 0x3a8c5c8830081873ddc5aa8fdf0186187c3a381651752156c7e587fb174e01041258bb50c422f0404084ef0e02062c5db424b85ae1554727416581863f7c0fa86230c4a2f045da82db1cb1030e5d78165018603946ff40c39eee2d540398ba904ce01d45da8071018607d45d882cf06a61b942688baf17722e941ed8dba82cb3ddc5aa816504ce2ea45d782d71ae9059617d8bc11fbe190c7bb8b5503ea1d642248ba90c7e0b441268e2d01de2eac12582d91b322ec43ad8d8f0f361fdc380808502ca2e847cb81df064e4e9428a44498eb20bec7ef864303ea389c22490d48eb33f7c0fa87591752156c16b8fcb174e1fec3c78bb5102615545dc47fb9eee2d5409580c30f8f382c5d247bd9ad209523c7cf7716aa01042668ee08eb30bec5e08fdf1eee2d540fa82d1049a38b40778bab04960b646cc8bb10eb6363c3cd87f70e021d645da84df0dc91d667bb8b55010a02040218165176611347cb424d85a23f7c7bb8b5503ea03b4266824d0dca2ed44099366849b3ddc5aa812b03ea030c12687bd1af63a240b547479eee2d54133826d17523f2c5d3474580ae347239bcbad174e1cd616a93768c770bfc1478ca08c6b13bc16d938e875b1344730403b976a2ea4161806d1ae6133433b8bc109de13d45db8bbd01220fdc3e3812b03ea07845d28ba100762d5495d87bd0f7e35ec38583ad105d17b65e084ef176e13d45de83f7012201b46b984cd044a2eac16087c7068b3b5c0f081e3068915562aa84f3178216a43398bbe8b533b1c1484555a73207d4017416383ea13c40b182d7273200ba0b1c547175a155c2aa8ba11f2e1d14380872d04ae095419282e302c6077c5d8455b83ea4e647134523808203c40408ba504d204345d644398ad23d9a1f5c2630586395c09581f50e0a36fc0428d191f2e0eb6192816a873b2efc3178bc087371c2c2b482630586395c3fd8bbd0aae0d4c12c8bb086a72e840ef8da684c32efc5d782fb175a09845d243479fbe03ba130c4e903ea00ec0878b5504c2098c5d482e50c6200ba130c10f1cae13a41a9826117561c043b1839b17520b941a3426180762d540408043008209821cdc12b03ea363c7188325039a2e841938bb105ce0f2c737435380762d5408784e903ea025c17093110e3e01d45da846b1f2e021471c92bb213d0d1e0fa80730c624af47e28bab1eea2e9a17dcbaf22262e92061c2fb17423f7c72b8bad1ae62ee40fa80770496204c5da80c50182030c1a38bbd1c7e139c0398ba921c618949c9939108710d1e17d8ba11fbe395c5d68d73177207d403b824b10262ed406280c1068e093421b80730c4a2ea21a3c7bb0f7e34cc3858163216a0c94002936e86734e045d242fb974a395c5d68d73177207d47cb93811b75092e5aa8e57175a0b6c16b82d517822ea45d5862304ce36643af87bf1f762d5472b8bad05ae2ea413382db1782188c16a8bab1b321d6c3fb879b05b22ec41258165825607d40b58557064a2ef41ce882b07d60d8c2c4816484972e9472b8bad1ae62ee40fa8ba1175e0f6c1258dbb1f2d092e72b8bad05ae2ea416c8bb104ce0b6c5e086230182092a126c1f501e235cc5dc8fdf1cae2eb46e28bc1102603bc5da84e31ee60fdc5db418b9b1a4aea0b2c3b1174505860888dc4825700d40b08bb503162e8c09584cd09ba135c2688bbd176e2ee42ce84990a0a423a095cba502c22ed41cd8ba9005a009c1268bc106722ef48868bad05f600ec5aa90f10c3e04ac5d0874700d205941a38da91cfa077c7458bb085f709345e0839b17520ce45de8027005a2e9401d910d16aa098c5d6424d974a059419c8bbd049a2eb40958ba107362ea41a3874702c22ed431583ac849b05845da839b17520ce45de8165004e00b45d2803b1c7a2d547c98bb882cb0e6c5d48161176a04ac5d087470a4605942ad8bc10c5609345d882d905be2eb45d593690cee36645dc875f0f7e3ef43c78bb71a1a2eca0b2c0ed07362ea419c8bbd02c22ed40958ba1022a03046b98e5717722eb41a982db05aa05945e08bab0e6a18ac17d455b87362ea40958ba10e8e045417382e117622eac0ef83271c75148e1cd8ba906722ef40c58ba302562e843a381150b3a2edc04885230ab62f041738bb103be38722adc18b17460ce45de859d176e16241cd8ba902c22ed43158fc08a4703b419c8bbd02562e8408a80c11ae6395c5dc8bad06a6059439787c30a450e6e1cd818b174604bc096917c8a47062c5d18161176a16242ce9115176d0e6e1cd82d7175a395c0958ba105c62ec40ef82dd1756023c2ad439b83162e8c0978035003e009c016803304a648b412a43978bbe13f21a3c027005a07d40788d7301de139c5dc433980660ce45d4839b05c64dd419c8ba907360b8c0958ba103c205845da818b174604bc0968747022a00cc95987370f7e0e5c6cd80110872187c12d83470d350e5e019839687370ce45d480330736148c72b8bad05ae0e5e1cb861f04a9148e5d8852302c22ed408a812b17420e6c95987370f7e368419c8ba903c2062c5d1812d00d21d1c0198d9b271a00445d5843905ba187c79f825a8a4705845da811502562e841cd92b30e6e1efc6d083391752078403487470a46366c9c6939e8a47062c5d1812f1cae2eb416b93010c3e0e5a1cdc33917520c9409581610b82062c5d1812f0066)) (q (ReplayFast.packedGroup 6 0x36646c78701046215345dd8439010908c60fa803b176a01d417d8bb11efa2eac0c282d1174207645d18095273603ba0c2c2fb17620b440c28bb9018608c45d081e104b22ef2118c2fb176206145dc82ad00762ed40178ba90186395c7bb8b550a9a155c5dd8bbd0872178411883eb176e1f5427e8f631f3d0bee168803b05f62ed2168c2d11756025c0c28bb900762ed403a80c303ea0ce407782e117fd0ce6061803b176a06145dc84f317fd0b4615680c3005e2ea41618f7716aa395c033808f1b6a3ddc5aa80c3005e2ea4131818517721c141308bb300762ed422683ea84c3010c9bd4185855a00ec5da8075018600bc5d482c31eee2d5472b806703ea139416882611fbe03bc1708bab011e0ce46da870503090ce6168803b176a01d427281f51fbe03bc1738bb105f7077c0f18e2085a32f04156803b176a030c0178ba905863ddc5aa82631cae0b445d8845508a62efc1a9891b0aae078c5de42dd825607d40b58335175d0b4601d8bb509ca07d473c8455177d0ab60fa803b176a01d416e84cd018600bc5d482c31cae3ddc5aa8263055a0b441a98bb11efa196216ec2dd177a030c0178ba90586395c7bb8b5504c60ab41688353176200ec5da80751fbe349216ec0c3005e2ea41618e571eee2d5413182ad05a20d4c5d8803b176a01d40fa84d309c213645dc8bc1176e0b9c6d242d180762ed41688bbd09a6114c5dc42d18076151c5da42ad80762ed403a8f7716aa030c0178ba904c604ac0fa816b064a155c5de84d309c213645dc8bc1176e09846d282e1175638c46c78701030b3b742258bb2807700ec0668184849b0c9409581f502b637aa01dc03b17723ddc5aa80c31cae00bc5d482c304c61b94124c62b049906160c28071055a135c1248bb6855b00ec5dc80c3005e2ea41618f7716aa098c72b8eef069e093631282611781092601d8bb903ea369401d8bb9018600bc5d482c31eee2d541318e57221e2f0413082e10c4a2eac6cc875f1b1e1efc38084350012391a0c2c0c3005e2ea41618e57030a2f0426f834e830b00ec5dc80c3005e2ea41618f7716aa098c72b82610c4a20cc5db8655175636646c78701010a3b747cb845f176500ee21780c3005e2ea41618f7716aa098c72b81f51f2600ec2688bc10dca187c0c28bab012e0b8407780711742092441b824c8493077c1688bb0830b00bc5d48f7716aa030c13182c309a2395c372861f1f262f04217803b043209245d882e7055a0b445d08ead012a02645d18bb703ba0fdc5de854b07d61d9c3e2827f030a1222168c1e11d162ef2156c02f1752023c2688f7716aa030c16182631cae09360338e7c849300bc5d48219011e13447bb8b5501860b0c1318e5700ce39f42688f7716aa030c0178ba90586098c12482450ebe363c3808e4700123af2124c1df089100be01782dd05ca1962017c0730186395c7bb8b5500ce07d40178bb91b4a2edc048824d176a092426b83f704de09a41308ba7175e2f047e28d9521fe0cf4163861f17622e840ef8432849b00bc5dc807303ea13941a34249805e2ee403981f504922ef427383468493135c048802f177201cc0618e571eee2d54124826117820b1c1a286ed1c22187c0208fc5174d09260618f7716aa07d47ef80ef09d22f0431082c71af220ca017c0c305d200bc9be8bbe805f030c01781658c622ffa017c165176a030c17481f5270a09542f6802e82cb16a431981f509e600ba061cbad01862efc124824d177205945d482d70c6615520b2c24d17722eb4124807503ea0b440b284d5099e2f045db82db013203ba0b2c2d1175a092403a81f502ca2f0416d834682cb2eb40b282ad17560b241268bb91ae63ddc5aa806705f6023c391879f0cd50bee1568baf175a3a5471442d1855a2eac10c82c91eee2d545d7824d177235cc5d6824900ce03b426684f109e62ef45e082d11a2607845d042d1811e1c843b5863a855b3ddc5aa82ad04be1cda156c24d177235cc5d6824900ea05940fa8baf05f638b415684cd09e213ac2798ba7177a2edc5e082150122415c1688d7b0a2a20d217dcbaf049a2ee46b98bad049201d40b280c3177e3ddc5aa806703ea2eac04782c91b3236fc6bd82fb067203bc26684f10e422ef428acd1320822e8219cc0991d36222217dcbab011e35cc7bb8b5500ce0b6c16c8bc1176238a474e42ad8e6a2eb2126cbad03ea030c12484e500ea38b4130865884930ce417d8bb501862efc126846117660fc41308bc104922e941268f7716aa07d412f82fd055a2e9a124c4df25224a9410c8ba704922eaa224c325190a2e8217dcde3175109365da8bb909a23ddc5aa8d73049a0594033833905f62eac1808baf05b22ec47148c4f27190bee0fa902f1c5909360768339060105960b28ba906721cc45e0862b176a05945d480c3177e0ce43988bc105a207d403a845508b2113c5dc8bb305f638b42248bab177a023c126444983ea01d47168f7716aa010c5dc8d7302ca2ea426a8449013203bc2ab82d91f2e397c03f4449977207d462085df041e2e9217dc4f109d62ef45db8091049b113c5d9845917763ddc5aa8d791c25092e277865c8467097c10a804104664dea0c5c6670cad059630f82d71f963f340b28bb91d5e347c17f41658c3e3f345d581f502ca2f0416b802f04962ed47bb8b550f721c9c5de416585ae) (ReplayFast.packedGroup 6 0x49c7e68354873b04e47b7439b8716073a1a9cb31043b2a6410e8569069e2c8c28b84231ec10d3e2b78950843b286432586a715861af440b8779069e2c8c904821c869f120c8e181331b962bba1a4d09d06ed0d1e09d8f26868b00d4011814a867f04ec09f897e8673254c4a54337813213b47d443338a0a084217dc38107cd0bd60f2925885bb0c4493642d198720b44604817316dd0b460b8816f16cd0b0e4a189450ad6251a156d05d0cb10a4636f83891e5d099e163877284c3079410442598e024c2a129c14320c214ca126c77d0639092e3338658849334b48e642478516480a122c11b1c01090e142865c84770cec1e683b48463124432e4215816604146a641f5820a02ca0c2c3851d8105968d8923682c7134c0f187c082bb0b9c7d6412b829e41a2067c1212589031e1c483e881871b4c92d403b80ba4912017c24b0ce1004e08182a71f4d003e2468656800f12e47e44005974a0014017810d175a0b145d882c117560b1c5e082c31752033c0038cf90e01001e017810d175a00141628bb105862ea49c19394800b00ec01780f11eee2d54002800f176a031c0038ba51f1e134c26a8013177a2f045d4854706a62ebc99c8bb0800f030c5d68f7716aa098c5d480c3175a00147bb8b55000e316a063c02f2732001419280c7175206142698bbd001e2ed4066803b174200bc0788f7716aa2eb413187090a8e3e5a063c02f1f6e004e0078bb51eee2d5426984d5177a2f0431b8162801f0edc0174007843e00bc06c8f7716aa09540038bad04de2efc82786311a2e2ed2003c02f01b207d408884db17722f042688637176900160038ba9000a2ebc5d283371cb9001e0028baf000e0f2c5d240079eee2d540fa8007174e085401780f101b20014009812b0e02363c1228325001e1d8c0618bad05ea2eac123803b1742031c7b8824303b22e8a007c007174e0854009812b0e02363c1228baf000a00bc0788f7716aa019c1268ba50f820f2c007412b800e2e9c7bb8b550082004c1184007802600bc06a8f7716aa04ac0ae8ba51f1e059438082611766001c3af8d7b0f7e08ec047809117563c445db423b9eee2d54017803b17422e947c78f9701e241045de8547176a39ec9bd4007802600bc01d8f7716aa05745d28f8f02ca1c04003810d175a00145d783cb1f2e091419286c5270d001e7bb8b55000e4dea0b2c0051eee2d5401d8ba102ba2ebc5d283cb002600bc07880671b1e003c3e0824d03b238c45d18bab06e64542007c08f011a003c5d58ba3217609120aec00502ba2e941e58bae82bb030c5d68013000a00ec5d0802f01b23ddc5aa81f5018e05740ec81e117462ef45d28f8f02ca1c046c7823b176a3e4c5e09111064a0ecc7188348847700bc01d8ba1174a3e3c0f08bbd000a19fc33b839d04b1059601780f11eee02145aa415d81862eb401d8ba11eee411c5aa40c780762e8401780f11eee2d54047808d018e2eac5d190bb0e11004e0178f7716aa098c7cc4005805e3e640028f7716aa004c134826304922e9c10f8ba8802700bc0788f7716aa019c01d8ba11762077c0ae8db51b7e36840b28ba9064e099c009903882cb00147bb8b5502ca01045d3821f005e03641294165800a00ec5d08bb103be3ddc5aa8067005e03c40ae87c10e02036487f823b174d05760028bb100762e8401780d901aa04ac0478091001e2eac5db815d174e08849658bb3049205943808d8f04ce43fc5d44267864e0912124c02f01b23ddc5aa826304a62ea20b2c02f1eee2d541308fb682bb001401d8ba117623ddc5aa826902ba2ea4193887c82bb4de4002cbb1000a2ea40ae8165176604ac0478bab044a02445db802f01aa4b2c5d3800d00060c9401d8ba101862eb411d87010e5a40e211dcf7716aa09a4118c02f01e202020b2c02f1f3205740478bab005e3edc0b28d8d270e089401780d91f9a0a4411841659eee2d543808edd177e05947e6415d80762e840ef802f01e203647bb8b5500ce1f046da87011b660614061815d175a2ecc1308edd04d22efc5d3904f1f8a08c65da861f075906167db802e82bb00ec5d081df1eee2d5401780f101aa034c09580c3175a2ebc199833f02ba2e9c02082691c21057610f8f7881874e640174005864a00ec5d08bb103be00bc0788f7716aa019c061908d1b5e099c5d38bbf02ba1f046ce8701000a01fa0aec02f00762e840788f7716aa00340ae86131a662ecc089c7070eb9030e7bb8b55005e00ec5d08ba51f2e08ec1a58bb101e204ac0fa86b310520d545d18311033607fc2c18360807700bc9cc80c3176a155c5de854d17763ddc5aa8bad00762ea4131802f01e20fac3ea81131772134c2f084fd1ec619fc7cf867717662efc5db8bc104c218bc1cd4113805e043c5d240c3975a00ec5d482c31eee2d5413180c30e0236346c781130492091c00b84348227030c3808d8d175a00ec5d482c31eee2d5401782631b1e04ac5dc811309a210c400b8245064a0732061c12b03ea05ac7bb8b55175a00ec5d48263005e03c406a80d302560c9435980c3177a15442918081174e010c16e8d2b1ef22eca061c2c31eee2d54131802f09ba2e947c7937b1a32002475e875e807704ac3e3402f80762ed4168802f09e235e45de402f80762ed403a8f7716aa030c0178ba904c6395c0fa82fb17623df45d581850c3e))) (q (q (ReplayFast.packedGroup 6 0x345a0d5cd450d3a0e0c1c5812b1ebe17040bc838703421b3c0d58b0d15060d6c2b48f7e86b726ac34e882d0e9e3d248e78b04835706846a2869d07060e2c36788030ffa04ac7af85c103562a742f185690ad63d2454b41ab8d9e351434e838b025617040d081ab0ad23dfc4ab9351138106ae36781a107060e2c6a28ffb045a1a74413878b02f24a841c78c6504ee04ac2ed8b831ebe182c28f85631e9206ac4e08b15137215ac1ad91c083571a74416874f0356472c04d82e9056d35161c5838302563d7c2e08179065206844e28b3915422be435086cf1efe20b42b4874f1e92473c59543bf938a2a8457c8b2b0d9e0efa095c51f07160e0c30585670ac2116c2bd838704160ca41b0814f02564d7c60b4d17a6a224ea689ca2305e62c42640c39106d12c561c8899095fb1a7c98287fd13061b443a88a9d125e1b5c09d85e31a8a06a2566c139068e1a446af493582724d7a1dfc1431fb90ca636a8f5883431b547ac81a1077e173c1c58d190cc20ca2161c2c3164218e62b78b1486532c843168a8e83431b5c1c1838b0652147c2488f23034118b658f89b1233a2c621dfc51f0dae0ca41c583831e2a182c7a0924f08b2147c36b85a107160e0c78a860b1e82100403a9281204e185c11b909686b718e41aa4329877e15a468c838b07060e1c194862d06b624d41c8899126b6050c8b18acb0b02053c1058357182d24d61c38383071634641df832906b60c2431685690a3e1b5c1de87a30f4e1de43c68801063e4a840bc92650b4617042f18b27028627021adca670c5a0e1c1c1838b1a320efc1948569072244cc316838707060e2c68c83bf06520e441d7814f126a1604496898106b62a5249ac38b070e082c1df862d070e0e0c1c58d1906520e441d789348c5b0e1c3168a8286b70d6c09d8c308c5b1b5c3168f1502f20e2c68c838707060efc1948b051356453c4a1cd51239d24d61ab8c808c5b0e2c68c814f070e173c1ab820b160a453c60b43298dae345c36a83290c5a29d2403c99f15d2467457c462d829e122c316900d06b518b61058c1686530ebc2b4858106b60ca452d8aa51552122c8b1432994ea053c183848b181230c41948d1315f1122e2458997027e2442245c143027224d21dfcd190cc20e2c1c18387077e18b46a5848b0a3e1244774882f1a8e182c6a989428c5b147c566848b09223cb4774882f0bb62e0c8be43bf87060e1c1c58661077e147c6b98afc877f0e0c1c586611a321b5c6a683bf0722201c3168d4a900f3c540bc860b100e157c1168d538c3617962278616877f19845478387071619846a68d530a3e4cfc1c8851f077e35a41b443bf8f261e3440087a3077e17926a9c6d70daa35d46a98a9c9aeb1b5c36a8a8924ca173c983860703ca081a6a6c38b0cc235326b9cf2d0c5b122c28f85db09223ba432b8d47105e2e0c31686169ad305e47744d4d9a9a2ae26a9c5cf0a0a180a6a6c4210429352e58c89b1151e2b7c55c81430df30c1c1c886f9063d35162e091889a3f0e1c1b042cb859e0b2c6514d198dae4d3a68bc54b1743182c78a4733a62a2e821b3c36906ce396c3998d989a27400453a41a18342169a67cc66323fd0ede18a83b699430e2489e4baf8b6e2eba642c1db1f0531ee1318fb898f3135c8404c77893a1dd24bfc6df12fd18d604c863498b7079c6dd4c4f81e64bb2620c03d261530e62718f5097ff05bc9614bc180e64af25dfc57b1e7900960188024977b1b6c89b4515837e1452291c1af0a4507b628b9318834707b40d14bbb820a4c925dcc38524d5101628f8404976f0c548c84bb58d423c125d9c40122992ec634f9186975f1b549334bad82de48f2012c01d00492eae2d890a29753429c85b44f38cae19742799102974f0e048ee4ba582023b9a5d1c10121851e8602f87a09743052c0a780611ea52e7614992fe8e6f0e141c5924a878b0f1439b46958d2a43ba5cdc42109852e462b88d4b0bc51b8e30886e296eb16ec7594b738c2e0b9487f42738c9209041394b718cc247825b7c6df0b6e0e247b2829096ab3e6c35c4a158b6e354a1a3c69f068d1bf609d86fc92ff16dc99843bf8cfa0efa4a9c6630de90a6e331829a8a67050c299494b966a060c4e249438d5e158a48dcdbd02d52226582887d828626aa41bc405092a03bc41ac5db246120ce3558c950d3520be32e882b8cae20a6170867090473bac8734813821a083a408c563023e48a23fdc28b04551f1e18483208f73060c1c88d651e120da23cfc69f1e4d1e6e353878f8d3a376a3b9c6cf061e20423afc51f1e591d7632985df12451d6e3d183bc8eb3012420592e701411d1e3509160885f01b4217473787a21b62398c139027e268a393c10d258d0856118861b203e016c15582148e4318c496b41a1833606840f885a08e132e7424f8b9a8de7036475046ed820202e2372c6df20551b162b2866b08e909b6136808320f2103a335c4e3093118fe08c81448c7713647c44637a6f6134483b463383a201640e745ed80be016c0e945a9824a45ba2adc383050a06640de917e8aab3cac6b24523824207940ce45158202138602c80b489b7197415d848989de412a224c5d3246110e601b828d05c2436a21ac43508722dd412f8c7a887309a412e8b72886b31e45b8826318ed10be7ec84df0de50fae142838305750ede8cf8f6d073e) (ReplayFast.packedGroup 6 0x6ac0bb830b0a020ecc32183910eb61e3467982770c2a197432c8417084214be27784988a0304cc24182b2861706ac0d4817707220c3c154812b07160c2c550831f0eee1e2c4a58368861706ac0d4817702560e0c930838b0d3a1be41d9839113062a640c183690f2a1e3436887a306150ece1c88b2482ef1b5c9a781a903560e0c1c582a9070e05dc1d98af9025614bc0a785008a5f1a9c0d0935b15de0c1c2888ff31ac61dfc32187df22ce14c2280c2a907060ecc1c38177075e0d6461843b387060e2c099848303d906ae0bb8383071604ac0d58aaa861719ec1dd41ab9586264453392890266120c0d542a982ee0e1c7ca42538cf6358a0bbc2a902ee15a4095838b070e1b5c36a8329129a14041d985c104a624644dc856f1389094e1298951129e0c2c497425384a615bc59a839d1541094e54b8253164514061c584a98fd64d7c4dc8139152d0ece3038afd02d207a44928c8e85530ca415442b783da0c8a154cd1f02ee15a436b86d50552175c0b48607124a4cf2154c38b129a1b5436b8387071605dc2b48afd070604ac0cf828f029e12a40bd8c0d011a0ecc5b380670a02183461b90c701f64544080810d1862001461581db058a00f40be8c35056e0aa4614827d0ece1d943828df700fe1344168855718650ade61582b70caa19dc61e450187060e2c254817b029e17d460b43b38716053c1c1817b0766305a254c911132e15bc4ce43b387161b5c08390c683531b5c9a781770ad206a436b86d50c0e180c1c5838715fa079c152855e873b060c0a18942872719bc32b4347a4e6480a152c45526ad06a60bb812b07160e0c1c386d50b8206a449f8aff0ade3d6458441a9854a2b3c53c89a3127a060c09c81a8854b26ac28887eb15aa2a0c0c182a48617060c28882a58b1e372a129c1830351084652d898502862a920f6c48b14e906ae533899102862afa0c0cb0b15062c14444835a82ff02342c584d901a105ee0bd848b125105f624f825282f704e409d8a6c82ef24b42bf85df02560e2c1c183870dae1b541c981770356180c3038afd03ae079c0f4855f124a05ec09c8917029e2c3c6078c3f181631240be8aef15d2162c8b18c4315f22ef42b2417d8722060c6cf90a50b9105ee4a8893b030631b44989029104e253a0bbc17d0afe1b5c36a81ed0c1a0e0c095838b0bae067c1c9892d070e317c046818302fe05ec5858951027230646e5814f0efe145c7b0853b0e7634345dd8c5102ee32345ec80f306160e741d98d9b064a0e44254417d8afe1b5c36a81ed0c1a04ac1c192610716175c0cf8393125a0e1c14788db11ba24ec4708aef0272317c60c818102fa053c28b8f611a1a118c5dd8c8d16f22f64079803d06160d1c1088c7f054a058432d421187660842254c3af19110ece15f82c5076632221a3c8e111ba236c56f8d77057e1402185c4d70896322a108c481094a0c2c6af41ed82560e0c930838b0bae067c2e08393125a15fc1c386d70daa0a3c37985f5218e0ecc07881070202043410888db12762bbc09c81a902fa07b42418c4716d22fe40028c2d15d200f41628511068e16342548253899e35da0f6c92d02560e0c36a86d7070e0e2c2bf83930bae431c0808211127604e40a785171ec207b40a58d410246094c3c088210a5e33d47428af88a5f40a4555425387063fcc1918aab045a1acc2f29348835306a43a687491a9e355c88c42118bae1bcc1d985f524c2067c1088b0b1282060c09c8d5103510846184852f029e24d4623800525122c8c6af82530952101c1088b1a8a5f145c0f68483029604cc6a081230a5e31b40c185db1d0a2cd2297c4830266145c7b083090bbe0e449448ac30d664d24227857d166a0d4c8004393925a15fc095838b07060e1c36b8b150b82175c2ea819f15062a6445d892f14ea22e445b852f03062a5c62f81ed09061bcc2fa90c7029604cc6a08fab076631c407881150f7235946268c6918da1d2416283931aae366c2678590962b24b42bf812b07160e0c1c386d70daa06ac3038afd03ce07a44928a83153224bc53a852f03062a5c6369029034124b61c5892d13052bf698382070c0d2b362379292925b04ac1c58383125925360f684831e46052a496c9bb133e0c2441389b90a2e07b4241813302960c7c091878110421a6c35186ab1ab6271248bc5171a223d82413c7eb06b51d1e13b847f0cb9176e1de87a30f4a1de440c8f18877f2a64297892e86b741847f741ab87161b5c36a93070c0e0794863412b825615fc0d542b385664ac409d813915290ace4a68917028624b20d5c6d50dae0e0c095838b24ca182c2e7851f0c06157c68884550c2904ae36b934f0255068692a8a7482570e1c1c1838b03420ca409586af0d6606ac54e89c115ea2c9c15986cf26a506ae1df912b03561b3c4038a74835706ac4d58a831e3e2c120d5cef91ca615ac9ad412b86520e1c1c1838b034204ac1df820b03560d6c4e0899f123226e4367874686b7053c49a8b4506b6255c593856f159906ae54e8a75152e1b3c2b58afc82571b5c28f812b0b460ca41c181a1035615ec7a481330d3a17042ed8a9d14ea24bc36785711efd176e1ad916d15e90d6e896857122da24ea0d5c5c116722a8457c86a106121b3c7bf856924323d22095cd4507160e0c0958f5f065206840d58a7515ea267c4038f490ad2)) (q (ReplayFast.packedGroup 6 0x333a39dced90b6a130a398c09522511c6638c8bf501fa2f9a38cc0f501ee3312365c6cf0cc23fea1d6c4a700920fc43da83ac802330bc008871885bb167416e459b811602445e543498b3613b491d42dd85ba0d241d8467d8d66158c34c865a8cf7133c24f84fd1bca028a33cc51d0a81196e93490ea886701b426f84328c5b14ac026840e8afb149c292803885cb015468e80d91f8a0b942be86310c2915f62be845d0c5915f696e80551a3a03642be8fc48c5b1854172c46905c918764e782f114010b96172805501a63472172c61d05ca43fc10f806f1e65187610f806f0c5a187412a80df1e6518b687b845121a9187622890e48c0f194c7ae45e58c1a07ac3014393872620ba2edd0e71a7e186a2e4c24309de3c1a2e1c6cf15f1164629c814e8b1f0a0c32c458d8d42050c84d437f8ca61b2a1a4c34906fd15f632790e48aab025c882453b811a38d2298c1ef06e22e0a280c51f0ac11296675867519951286595856d1671122e1d791d91ea90efe84b927e865334d472d4253811e0b046da422b98f238bc95d40c78dbe0fb419d80c6835708b46e3417b89de41220bbc283045504ae0bd838b065227140bb817b02560ca4129838303562bcc1df813912a90efe9448b2e835705ec0958329077e094c1c1848b0356128483a8a1683570e0c0d5818302f60ca457c41ab84a6122c0a1852902f60e2c09583290d420e0c8e7874d0e921d446a787dd1aae128436686d1100e06ac3e344a1a51a2bb2245c6d7269e05ec1948b2a849709dc12543bf8daa3d640bd838716210eee3f08fee84a70ca412943b38d9a1b3c537430b87f64422129c17b154106b60f8819e835714447d08ef10a62170c250804f20a106060c18efb0e8e164a0bdc6d7269e06040bd81ab1b961dfc3a781ad0256094c6b283b284a705ec0c081ad04a60e2c8c981ab0df2372c3c0882110da21ac4c5830b136a0cbc4b343b3a3262c8a129c387035a06040bd86d7269e464c58241ad830206ac0bb812b07160e1c36b81ad160e269c9a7839d160106b60bb8901030206ac0bd812b1b961e0441081ad04a6060c47b86f915820c2c596832f1425094e0c0817b0356372c3c0882102ee24041c5886f0df2263418589bd065e25aa0d6c1770716094c0d689c084a706040bd81ab1b961ddc3c58309190205dc480812b11ee0d4c5608d630616286a0d6c18102f606ac6e5877706121dfc3a78d570d9e05dc36b8d5f035a026c9a78253094a3bc45934253830205ec0d58dcb0eee0c246ab817707161b5c9a7862d0dae108430a84c90c8611fc8ea8d62835734640d542198d3a45620d5c181070605dc10c812b15d61b341c5899b02f62b8c12983830c9e2bc44fb86a5065e3fdc40b86610ef22b6419184210355094e12986611eba2b62129c69d0dea353c3ee8323231a08b430e421982560e0c0c0817b1a320ecc10c856b15c21b341dd8aa50d4e0c1c8a182531abd0eee1d983831a3205ec0c082190ad60eec57286a513ea19241798de087770e0c68c817b03020ecc10c856b11a2235418543b39a320e0c0c0817b070e464c567421984320f046fa87a306d31a2c8324219a25a19ec89686bd103e200410c4181925e0e0c53a8177153a0604095817b153215c4367869d1aca15543a687511032201435e86790bcd0cfe2b58fee83030e2c4c1417b830205ec1b48a9683030e2c0bb817b06d20cfc09581810d6a445c1d983bf121d0ece0bd838b0276260a19fca91067e24aa1b4c6d7026648920bdc6d7269e05ea1b3d097205105ee1c3817b06ce0e2c398893c86cf0e1c1c5887d02f705ec1c586d70266489449a432f8d4a192435c432d8c9e185a185c64f061505ee099817707161b5c0bd85691e6e0b264e0856b137105ee0bb838b13820e2c0bd887310ee264416486bd1ab6190c35289c3061749cc799900e85930604367869d102e207c410880310021ea489c417d81ee05f210cc67d0bcd060609986d7244a06020d4c139126d06061c18a7507060e2c0bd8211030204ac0d481431332219443486cd0a22258c32586bd1bb2205c33087db132a14b42038f230c3644c411a8f1b1a8d06a61c1838b070e06a40c0838313ea192c859907283030e0c1c581330dae15a479b81770302122c53641818ad6266c0a18a7082f705ec2948383071606040f6417b87060e2c0c0899f0dae0e1c1c1838b030206a4192813302f629b479b8569034244ca0bdc6d7070e0e0c1c5818103520c94099813902f63cdc2b48931226506a64c98a69027224ca0c0c6a70d3a05dc095838b070e1b3c18781a9030226a48e28d5b0cc2205c40a87db0ef6086419781370286050453d88a514ee144486091690ee60fd43718a7e84330e2c1c389a512f243048af907e835708b430d418182ee04ac1c3838b03520c3c36786a702660e0c36b82c9238a19840c08517043206aa164c6d7070e1a742b48f3714f20b2440b931713f90b263bc8803063a1984116913515f508663538d5b102e1e34187832504320da44988b0d253e2a0a154cd0d0cad08660c18a7b1ab224fa0d5c9a31e8626820d4c39122660e4418786a7051e06a43c68cf306d20ef43c187a502de396c3c3872f06561d94164821904f506a61c8830f0d9e1a9c34e87850f46205c6e7832b065a0eec35c816f0c8a19ec740836682ef04ac1c581a90552) (ReplayFast.packedGroup 6 0x405402d861a80e313d43cc406f803615f4968803880cb49c40ea4047808e0a5410b809f0e2a09e2015c10d224900a63848b588037006c8098300804f0fc4205401b9116215c45b80c72362006c1ae8029004e41c448088f30ada04fc8c988d906b623e2014d0710052031c09e85b10655009e180807300e20c441cf83548037031c8d880290da6240407380e301aa01cc038806f00ca00ac013801b026a41c40a8906b041206d40e285bd0b6212640b28075118e22cc47888ed11f204fc5b38c25181230d403d8079047e08f40ac815b090101d6073802b093241c403a88ab113a229c07288ae80eb039c015849900e201bc00d802720e20544168856900ea09cc67a8817103e1f6c40085e30b82159c28791bb26aa239a139c07100de0b442b488c1118a04fc3ff8c35181a162c2f14135818e46c401486d70da6240418080e7005641c4420884d10aa15ac8cd883b0b7a16c44258499026a0f9c1c78165108633d440a877b23da20f4327908682cb039c07185dd0d2904d642789010ad621048cd883b01ce038c0e280e51086177413940e58ad633d440b881f0fb6200486090050bcd00a601480c71f2100a60728165005204d212ecd3320b104d6013801b029a035406381348053009c00d814d060201d403980710d661a547a08699205a0d541e683c9005209720b2c0e5018e0594359832b804e006c0a6902d01aa038c10485c1120201cc037906f0ad20cac45985e3182a2d7c3fe825f21150cae816832b004e006c0a6884d1722190c60d432b8ffe178a0b2c0c701ca009c00d814d01aa04d6071820902ca0d742b492e920d62154426919b1081039606380e5026a0cac18080e701c60e542ee8195233e23221cac27311910cae42b8135018e240448486a711e6374c2e08f1711fa1aec45b413590ae23cc063890901ca04d41954273860201d4039807104e50cae480857111920cac2f187ff027e22da195c30100ea01cc03885c104e71a543598f41079642e209ec07500e2463a09ac0c7120224242b8869d0d4e33d46e98817103a205440f87db0ec21dec40085e709a62374367830f065604f409a8272827b056c0f18fe0826b20e427b807500de01942888ff121821a4c09a813d080e11dc1ca864f12090e561fa86110dc613ec37442739072134c2e0807500e2019447e85cd0a3e1fdc2b38e450d5e01ec07e827312090396013801b01ca05441ae906b10ad00a600d802910e608e2195c30f047e0e5419540e5818e009c00d815107a2059423580e701ca0354039806f003600a42868f6b05fe201a1e8c3010712006c013815103aa031c90b80e300ea01c442283d105563db41d8851f1e82423c32e43d186020e2436c830100e601c421a83dd07a20d2a21ac07300de10d2422c3010712006c013815103aa485c8d880e501aa01d4039807100de00a417f8239016e2dec42283550d323d042b1908f08ca46b2422c30101c601d40388027073e0ec428f8f41211e2e6a12ec07300de21f44228b6304ba2d92422c25f04d2308a063c861108a219445080c702662224039806f0052006c11c80e501aa0bfc18082030869031e00d80e501aa0bfc180802710b60e2410180c710d6054442f486b80ea01c49a4485f8602080c1c486df2536073a42dc029003608e4013885b0296217c117887c90cb0c040718027263e16cc2db919f107621c442f886510d640b4325856f20052286812830090e734e4180486190e62114430830110ef16dc1c48ef2908b236c1ae88db11aa211400d8027034a052c180838701c60354039806f09064094816931f0b6a02d415e83db10ed211600d8301004e06940a588d501c608b42419025205a4c7c2da919f108a238446c88d1114215bc8cd48e18d9e238445988ab114e192c2b786611bb123863678ffb0cc223b4473864b0ade4722422c8451082213442586cf0cc2163246dc85711aa069400d830100e201bc013814b20d242c416848d581ca0354039806f05fe39c44ea807300de039406a82ff1ce20c0436f88d50db20f5c21a48d581ca0c0407380e30056009c01485ab263e16d424c835d233e2e7a444c483205921f6039806f183a2d841318c1e90ef2d7c60a825f17a521ce439832506b921ce2bf88570602006c038806f05a2009c5bb8203029521be2d68f46900f08e45bd4301900e0c048368360900f3d6c403486d870a4242434c4d10861209e2c48498900f0d841804783871602c415e4585818201fa193c5b3269d0c0642b807100de009c00d83010a520544168857f20f90c06180890900e201bc47983270af62dda193c0e501c603540398071041e16144038325076a0c9c66b8c56864f03940718807064a0ed406a820700e201bc107858505a206bc0e088e300ea01cc9a486971eaa1e0c0b88b93064e2e1a403c8c9238636c234ac07500e601c434a8f408f071e0c46e48058a721d0a180c07300e20c0434a91bd1b610c0607280d50602238c071807300e20ed4464888b05e63152307c60f0dc51fae1348b888fc31a642be87dd85160df23e3c061240d1ee61428f3106f60c440fb8e1f1e0d1ed634d837525f11e9635286a713d91e1e34b86990c82411486a4785885218523bfcbb1063e1a3c3488f4a8eb716ec2a147519ada107430d474d843e185a37fc39117161bfc1974749893e20223a3c6730cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fe1798a3e958b198c562430380b60c0a2b8c5712481290e3318661148523066ec88c10f1d251e2b7893692272c7458b856d128d22ce4898571116528fe1778a3e84af095c4bf874c95ab126432b4acf8d6e3c0440b86cf0d1a1f6c29689f4958b0bbc5aa4ac18cc619845224aa58cc619844e54a838a0a19aa53fc663241529ee1738a7a8ebb1d7452948ab861e22aa53dd17524ee168a53bc659012e48cc01c4a6f89ea20ba460c6a50d4e2302534c6cf15c1286e3668b3493831bd406a89c0942f17544c24a15883600e20f7c377076a0ddc0f7837c942739542f98eda8c1b118430649ff8b9e01ba4f6c1950b62149424b85a693bf03b48bc4439887226821c8caf5161a0e4456349c381b2036c33849c18d9a2c8a21dc401087620ba4ded3470569255632e89550cad26d6146802e8cbf197c32d49578ade255a250c4a112b5176624a85d893571b4c1f092fa9353478c6ad49a78d2e1a646ea45618ac211642b349a5a3c61ae24d1c5d50c092686247865c933f3f7c4c54787888e1e1a4cbc4a30455264e0f8855e85430274150498ba28e488c01c4985a09220ba4bfd2df0e4219622d9c5b3204905c665a817118a525e69b58e1101e62fd2310c6210c4618946704621995e188465d4959821a4a124aac2e105191fae3f58b8f1702098c64c47eb994e1fac649429599222f7414a8ca2929f03640748208929b3834104494b807e00f400244a5894a33b4666867719d1250e0768db89283043c286493f99c232ec3128ce686a348d41a843e787da0f9c7b482d91d9124f6216814910dd24d60ac863292670ba4879492d82662efa495c09701263f92494c22d1e6919e679a8429268a08dc33c4925845a4cda470c64f11c11b8e1e886e30071245e52791cd1421243e07d807e92130b4430d49058f0600ac0634901848229fa371c1910dc6122a47ec263197d0fd607683f491db03cc47645d38b56174a37fc6a50dfd23e60798b9c819302f406448f78c9e47e2479c64f202114d636f8a14824b14d4092459b811a166a29bc1c30a6e053a478c6a11fc5136e26d86588dcf019c373426d806a4362020c04104d9137e26f932a87eb03841fa48ed80923aa2473c1dd25a91a2628f8688848f025c123463f82e618fa064c0c91afd05160b9814491c71b3c7fd44ad8cca12b221ad1db08691d1e22186af0a2e204479d44a58e8e1292207c57f081d238680891fd23f123762dd934e91b7064c9324303855e0c0a46cc5ab0dc923560a18b4726a5103e28f85cf234d006600c87b3081d23460f78e1e883f107c2654543884a017c2a14197832e23442d28699193523460cb85a691931a9c8d548c7965215bc4ac48c5966e15c44ac48c1958a15ac55e48b7958e15ac55f45d383fa174a459c56f13651f861c087e0909b213415a48af82863faa455c18306d50416082919881ab222406a48a7829e0012450c143000922764f8888ba0fe278a444c68d0a5921f63538307027e15bc80048458836185212acfcd04a91906422864090e70be4102838707d121c602d805f03a921ae325886a90af192c42b402f805e1962092c1250e8521b63218f2890d719144ef42d7806e0b5a42bc64513fd21568038fdf0c861854213841708420d6c42a42d7806a215a12ac25505ae0ad2432c6a51441218606c80ed0a19217e79182d087870f0c73f45d38ba6182242dc6430c290ab67e682ac90af3f7c32182d10c2921563598fdf0c86185479183470d36109c8698df9192a13bc32c484f84aa417480e484da3320ae2425c42d06cd2116172847890873c2c4364841882a0e5241ec5ab0db11ef693e87bc907715ec28b8eb3244a112c87d48358a3e20d229fc5170af614fa1d5c6cf03d90ea61d483ab01dd20e627a82db01dd19f60b3867c906f173c8d442fb873e0bea403c661250d094612892748fff0b140b147f7874e03ba3f3c35b0cb51f861d084348dfb15bc37e40e38b7a038a3dcc511243a372a3d0c57921251e662da860c8ef702c42de81d08c23080c6e4861112fd19b6336866f01dd1cc63f385928e2b036c07582068e131c2438a849f093a2fba38accdb094e2fca014c02916ba12742538b5a8e132fd467184a319b9019603281d2818f0e2c06346e99c920ad2371c1ef23bd006e00d87e08cf3006c33c45558036155235dc01b0e6119f600d867c8afb006c2be465b8036196a1b3c01b06cd1a5600d87a08d27006c5d343bf80360efa245c01b091513ce00d84f2868f006c1a34689803620da308c01b16dd091e00d8246866f006c19b45a9803616a22e6c01b1b4900ee00d803a8a83006c9654161803605820aec01b02b914f600d935c8a3b006c916450b80362df227dc01b2291120600d92d288ef006c98844358036479a17cc01b05f1101600d928a87eb006c96443dd803644321e8c01b17710f3600d84048797006c92243c98036494a1d0c01b07410e5600d853c86b7006c84b432b80364762180c01b23b90b4600d901684f3006c8114273803638b211fc01b1f5508f600d8f7c82cb006c7d7415b80363bb20acc01b1e1d04f600d8d2481df006c07741358036142a01cc01b0071039e00d851c81cb3b342d240e3803602c47b590830a42368c0e940d59fa61a248e240c781620aea05dc38707d901ee352878e80f30e0c3dc4075885a40dc2a040738176) (ReplayFast.packedGroup 6 0x6c06a86b507ce0eac26d89f087cf0f9c1d5c0d500361ad425589f0872b19843c7401ba00e1a9c00d86b90c36101c1d5839488932a942244395943e0b24505401ba00e006c06a85b7204a06f41d586a70d720e2c582401ba00e006c1d586a70d72206434e8aa512b9006e06a801b0ad22ebc80383ab0d4e035443b86b50d72205c30d877913c63fcc099801b0c2e25fc55282fd06b216dc50991f7072a06c423489570f350e562b482338b9e181200dc01b01aa1ad443b8232861f0c3c1b5401b8036035443b90070d4e1adc40c85b707561a74342839524c22a9437a43958c3610b420e8fdf070a271c371853907291a1600d861b080e0eac55290070d4e1adc224c819102e1f6c4e0401ba00e1a9c35b88170ef211247f981330906035480386a71fbe186c00d84070756122e5528ace88930eac4f1430188c21194301401b90ee16dc1c2819513da1f1c180801b0892122a1d5d29907561a1406a86b5037a136c37f86a724c23fdc3308b190ad62c7a37fd0070d4e1adc40b87db07560354342861b080e06f435392611fee198458d90c11631136e1c5861b09b60a0430b897f0b6e40941ac832d08d2261470a89d48757186c06a86850c2e25fc80386a70716418c35c83e7102e1de42d883ab0d6a1b8423486ff0f4a460c1cd47a5a4ba063c65085b10716176434482f905020ad237fc3e107be27521f3c0d50716418c92e85b1204a2c2430d88db05a1080e10186df07121ad41ae83e68d0b1ad406a84ab0c360eac80384070d4e1ae440b8779239a291c35386b9102e1de48e682c914a912be4c2846508d2388c3f544ab90ee12ba1d5d2990d6a0eac1ac861b080e185c4bf86a701aa401c34284ab0d72205c3ed87a50ad629f41968aeb153606f437f8a708f4b1ad430d84070a5a1a341199007144e3762342c6b506b2185c4bf861b01aa16dc34285690f4a0e2c08e832d08c211a44ea92d90056004c32b860525ee07423d2c6b5095d1a1611984af86b2185c4bf8aea8757186c20386a701aa401c43b83ab084612ae5428a9105923fd21d5c0d510ee186c20386a71a063fd440b87db12210b2640e86fb102e1f34255426982863fb488d86b681ab4a6406a86170c361194327846908c2101c4bf900705920eac13484af12c226344c4856b09f2198449987ea895f050c8ce84af0cc22ada134d1f113d62acc55d866109f223043428b4b04d22cfa1d5c2c92532035430b864f0c36101c3d29007157e0eac1c383eb107a1ee40a1898f13121a944cc47b9895e198455a87b915450eae1d584af02862642257c2191762471a1d5c6630cc228ca164d29901aa186c30b864f080e1a7453089d314be298c33086a5065e205c3ed8fe314b60fac46c891081ab4a64803861b095e03541f583ab200e1a9c35c88170ef219844b98b1881ab1a9c80386b9095e4a6440b877912e24a6445590070d4e1ae440b87db0ef2186c203891725460b2406a44afa53222ac80386a70d72205c3ed878d0c36185c232864f08d2109c203897f0f4a1a74257838707d626f44b4891114d925a613b8a890cc22a144ec897b151629ac2b5913f0fd60904187836b0026069c5f144afa53222ac80386a70d72205c3ed87cd0c36101c51384af122303542b58a9c895f28a45488a8512fa13e425748aba00e1a9c35c88170ef2186c21392990f4a22ac488838707d626f441e827712d226b495189998cc21ae440c869d0f1e201c4cc49ad8cc21ae440c869d0f1e201c5344969902e1e343bc896912e74a8c4d8496996262b5c8bb89ac922322ac80386a70d72205c3bc92990f4a25c435386b9102e1de43c786cd0d9e245c43e92a312d216ac372891092d325cc8e6896892e3290c331866112e122ae80386a70d72205c3c6861b084e1e9434e88d9070e0fac4de883d04ee0ecc455880294db3f8c53648ab8cc225ec53588ab150d23663d29007144e1e3c36686cf1532236453a43ab8d4e1ae440b87791fe60eac3c749c18d3a270230cc64f0c31289e3308663144d2a263308a88960f327c5cb8269198d2bfe6ec89dd8d9e27ea4ccc6cf13311e9630d84210f49039624890850b5e090c41784f501d60392498c383050a136a3d2c7a5051e185c30d86b507d60ebc4ee929906b225fc2308469160e4d6c2b7893093bb1e9435a8232915f1b5c15e43eba1a201741f54233851e185c30d846508c211a41ac897f193e32d46728233172d13ee35784fa8f4b185c32787a48a671a7435e881710321f6c4e088af0a66198c4e649c7862e2bfa4aed287143114ce860853313b922be4b490c112cd1996586852d0d22271c45789650cca25724e3c9d90cca271a586c9cd0cca28123d2c61b0842186c80a8617200e1ad4230846906b225fc17e8aeb154a1e943c7895796a22d245a18b4d167a2d4c14b82329113222440144ab89562dc40c5c47f03151ba62b58956849f3f3412786e896130a0c08e4b07972632ac66a823319392c1641087a9102e1e344f889fb232a280a580c2870fc11fee3fd82d095ff185c4bf87fa95fb3f349004afb9f9a00ba2b0cba10ac12bd630b846508d20bf43f58aed9f9a0ab44dcc24f005d20f636f883c923326e42b7891895d7185c30d846905fa2752572c5ab0b452b860f08ba8946f198c3308a36947f0a0c26d461d947e187203dc66300f60ce256fc6312599)) (q (ReplayFast.packedGroup 6 0x107a408c4430d5e204245bc05b1f8617a2129c0f504a522ce79a81769157133c24e883091131cb46c684dd184e42d2439d04d138644ec3384865a47e301c4328bad16d921966038b5e8f4b07543d281d290bf204c0748de6909740fc24c4841a47620ba41bc06700da2e5240fc4e90ce120063698fd08ff732bc26e8cb68fd73c846f682b88f731ef43dc8ffe8f8f3f3491a83768f7b08d430d47b9a25e039a3d2c1e510251e6e3598bb68e671e0c0bb46ff8922434a37ec5790f111ba63318a2c8dc7170c50d86b786224942342c6631faa483a156c21f055919ee30a861700c6196a332c41b08560d6a32fca4d028625d2320c6cf1479183635687bd069510962bd848102921094989448f891e14820fac05b03e9176e99380268bab0aac2644481908212022e9c283018d003e336800e8b9f348c32b865d015215522dfca6f0cad15fe247803880e30e14038406f8b622d3c0374413891e104c90845718dd247ba283c5071acd15862468657087f123427491ac887710fc21d453d88ca11ac84140718b7a12448428ca9032a065c03845338ae2251c571450f903e20049aa44af895e0f4226dced502d60c6495341ef850a07ba257c28b086912ae248824281570a1477e85c901560e82245c2851e0e19bc0f744498d9a286212ac5790b9e095210cc2190d0e1a3c6b140e38716038a1c9c26307250ffe36f85d287db034c43942598c9e19020bfc1dd02fd07ee01e825880df07ec037439389a243c215ac0ed072509562d687331e91093e183830913c9089612185c9093107ee04a80990b4905de196807280f7198452340738c36109c20b82b500e601ec1c5801b1fbe0d6c12781770cb501ee03988dd0c3607ec21384170036401c7ef835b04aa0894928807a844b089400d4255856a1ad40fd86e1080e01cc00d90070d7a2bd45528aff17561122127c24f04a90f5e07b867a83f7186c21180730c363f7c30b82b500360ffc1f68fdf0b6e3c8c1eb874303f608047e48417084e0f244c2806501da175436a903287ff186c00d8427044b0c4479182250cbd0fb6584885e87af15fc230844f106e285c30242258c363f7c18887fb044a26e2039c01b00e60f567ef82c90c350e5634e8395102e1adc34391f2872b1f6c444407380e60ad400d86b507aa006c791861b00e60fac7ef861702560e5435985ab0b9e147c2b043d59e46186c7ef812b0dc21b642df925106260b421caca3f05a101ce35a82b507aa053c105861b00e63f7c30b801b07da0f142278427082e119417e83610792456c7918395033a0f5a1f6c14f056a0f54105861b00e63f7c30b801b0d6a0f14213841708ca0bf41b0853d07920e548b283d687cf0d2432b43d59fbe186c213801b082e0d6c30b846108ca0ad492889850e2a268a1e3c6a511890f1630d84690c2d0eae30d84650c2d0d3634185da85f7262c01c8699088e159a15ac01b1fbe186c15a82c9883a212a15ac2c907120ad417d861b1fbe006c803832d084e105c1ad83c707da0eac03d42c985f6186c7ef801b059249341968427082e0d6c1e385bf07aa0f143598afb06990b2630d8617078e0b241c382bd1dce036c327898485930f1c00d82fb056a186c803832d084e105c7ef835b059201ee930807a87af2bdc459407b8d6a01ec49142c99eda0a2c32d42b5856a0b241c3861b065a0f9c1eb84271fbe006c20b835b07db28fc32d43d7a49a0e1c7ef9063005e0a0c15382d1032626aa15ac2c9070e186c2138fdf0036105c1ad83d705690f9e16483870c36109c7ef801b082e0d6c4de83d78506196a164c61b00360cb416483ab078e186c2038617200e2614076802f1f9a12bc432848a87573f7c1cf8f6d05160352164c61b084e006c20b832d0592388c1d5898485930b2430d861708d211941e3839487573f7c1e442c98c36109c7ef801b082e0bec16483d5079216fa164c3c705920e041d542c9878e0cb430b861b080e401c1648033055a1af42578448878f3f7c30d84170036109c1e442c98c36185c234832d08ca101c7ef801b200e0b441e382c90fd634044dc43c78c36109c7ef841706b60cb457e87fa872b186c2039007160e112435e430b93260ec2180c3ff06150bee30d801b09b6186c7ef801b05f60e1c41e8a3f10bd0bee1eb801b0c36185c17d86df0db23f7c2138417060212ac1ad83c70d6647d479f42fb80360f5c1f382fb10ee186c30b9007065a113c2d586d70dbe26149308e2307da17ac2b491a107290f5e30b861b0a1e1b7c1eb86d88a1f0cb400d83e70c36185c299898501da00bc7e68877084e3f7c20b835b08c2113c2b49007134617ac791901b0ff6143c9308395918e1a9448c839516321bf44a445338dbe20f42d583d687cf186c1f3801b09b710b47ef841d06cd0bee36f82fb0dc90f9e00d83e7070e186c41e8a3f1fbe217a1f3c4db07021b5c1f388770dbe186c2038617200e0b24232846909563adc58344db87ce21dc36f801b107a1b641d582fb873e0bec4ac83e487cf1b7c30d861707ce1b5c1ebc3d70957119430643e790ee20f41f383ab8c2e186c1968407200e2614076802f1a020eaa1f3c83d200e006c30d8877080e185c188832d15fa0eae257853285931af457f88170fb6199200dd29900350356213841707a1006e00d80d50c36101c80388b7158e2ae416486bc81ab) (ReplayFast.packedGroup 6 0xb04149871504fa1d9c3b1870503f6123c412471586c60d9465592b514f5174e0838c7c8213174c0848ca5021e32cc33f84711971174e0808bdd021e32cc38a8caf04a6036c06c80d3170e31f411f8ca50ed61bcc3c185d318fa043c65983f112b231044b9897192e21c424b9c0d301b6036411f8ca505de20224b8cdb3257d256601e8e248f07329464889591be242a23b5c49b04a604045ee810f1966127c65883490a921a6a3b2cd8d257d1c562a38253821e32cc65b82530bc231f465a810d194a0f5c65784590de7043c659867f19710f5e0878cb3196e13e41eb8cb101ae036406d810f196631f40ad8bdd021a329438a82930de51c5606b80d901b6043c6598c7d02b62f740838b87021a329440487111b661c144128959257e174e3098cac87af043c6598c7d021a329406b80d901b6056c5ee8107170e134c1fb83d7269a1d221ebc10f1966127c24387c50e0a0bbc6204253821e32cc65b84d30ba632bc0808bdd18fa041c0868b87194a00f41098cb1093e21c41eb82eb1cd1084e0838b87021a32943c1810f1966134c078821309fa1f4c38787151011084e0868ca5020e022c036810f1966134c07880db01ae034c24d84a70caa32b465183fd20920b0410987670eca1dac3828df7208225640ee8c5300c6318409383c884270a4c160806d04f63dd4109801719221504864825303ba0784630812718a5247665883f7093e24723c1ccbb0f0624c24b4c589209125866d9937092b32e1c4ea90cb19211bce33b86f31975174e2e98931994a043463e491f88a22e1a412cc7b188104060808c7c8f0f153465a45d3821e32cc33b867f197632e431789c28103043c6598cb709a603c4045808118a601a40f087868103022c0878cb3196e134c07880db01b2034c63e8107104a2e1c6528067007a21c46588401010214ec0b18c611956174c73484a7195a19fc47bc44f1971174e0938b87007a32940878cb301e2034c63d89d5123e313c381870f11ee174a48fc1271daa1acc2a68553196a1a54482c1731849020601e810f196603c438087d1010213f463d88f7894e113c6564871970e00f40338ca50116043c65984d301e2036424f83d709fa39a414782930fa22754651853b02c63e8c630837319551e1e3e080d10fa2162427e849b093e1e1a426cca5108b19dc65d47c78cfe32923c3c56519611e163d58c768f07043c33b8cb28eff155c657477b9f3a1c5614986f38caa328a358d08f18c119e632a8cb08c7b0a9465745d38146028414981a51f62328a087c10f18f914f665b85218a96314a263cc7b091f184c4ea442b87be073a201c49109fd01e60ca828500f10e7e057842b099104c64b389db0272247a097c7150de61aec38f813081c70d6c6de40c78716031c7b5877b0242038a063c0c701c61a0c007812f0b7a0e2c36c86ab0dc1038e07191311fbe25242e9803881c7106c24740c7825e031c1c585bd025e1b6400780e30dc104be7ef85bd07161b6400780b10be60474263828102b1038e1c585bd0162074c7ef839f025e04b474240c7801e031c01a8023108a106c20191e5041e14f4074905301c50e7e00789491209031e2108520801f16f4058838b0db23f7c06387850c2e003c9378eb703fe07e480c828101de1234263881f0cad031e8988fdf07160e7c7b5877b024218f4063861b0506285231ecfdf0c26123c4a4439f8b7a3adc0ff81f90f06406430982810a421734841400f9fbe02c42de838b0f0a185c9378eb703fe07e480c839f001e2f0431e40ab837a02aa336d24d109901e603c910a8cbf1a8436786611ca5196e369838b014e4c8448a45b98d3e1dfa2cbc5b90cf11476142802e876f08bc14d439f9fbe19b21aaca09151a08bc52241d58b3a2922092c3f3094618ec90f80a081cf197c51640d583fe03ba061c871047102961c08f6d05160c4405287c723a6035436c83df233e0e7c35983550d6e459462c869b0cb621c407380c3024a186a073c05d0c35029635b86b101aa3db4145831118b2467c1c0869b014a148c09281d5036e039c937861a81cf052407341d5a052053a052d19f06221ac41db86570d6e4cbc1cf80a522ca0d5431890d2814b467c18883b70cae03547b6828b18b20e040c6866d03fe0754052865a876f3db432a88f681ab03548cf85970622409a06ac381073e467c99786d31eda0a2c1888c59076e06d41f48e230da6341406a8d6d04721264031900f105d035606a861a876f0e041cf919f265e1b4c3c3831118b2067467b801f006a147435983b68f0f383c8a0403180621e1c4c5478f83ee08f2245c663241d0fae36891b70f1d02ae898838309560a147838243134210d419593411e6202ac5c2848b19ee1472118c1bd050a186c498823107d5255e3bc87db12ad09c632382ef048209c48e64957863e1a448dd494b8c962b121c6c1c10719252611b82350071251e4a5807e894315c425043c9879205aa499c0631f92466411a806e92471a6c695812d0a81245e036809109ae36d2342c46f0c29065e2b1855f0a3e34f2038c19700e1173e342824b19fd065e1c285b1092232a40cb85e90b9d13fe32e82b51f4510fe210861b22d220bc32e865701b613fc21f84c500b642ba0f7c3831e0e0a1489889a1086a0cac17381ee922308b447148d98cc633fc6e88a7e918b1a8484d441f8a0a))) (q (q (ReplayFast.packedGroup 6 0x1f040b181df03b632dc6298c6109da049c76a83cd12360c44938410998fa3a7c65580f1170e019c07b808b00ee04240d286ef0e1a1eac17f8e0f057e0b543e0816303be076c65b8c7718a63184658812705ba3b52084cc7d1d3e32ac0788b8700ce129c07b808b00ee04243e987d10f860bfc15f87c102c6077c0ed8cb718ee314c63092b71961042641885df129904066558095012e026471b8c61194613141b288ce809f00745c38ca517ba013c25387110f8a202433b82931976328c32a87751961013e6528b87080e36cc3828c41104a27540278c2500be040495f8caf0212154c2a69052821311640b84101984a047c0b88459257e32ba027c17302da32d462992bf0a9a32ba00ecbdd094e0124027801d00aa014c6488c25020204246528c9721521d54388801725550426253804918fa03c4084810d195e1ec422d84110a5632d2086c4a701ee31f438887d50dde13f40d281a70bbe0bd46304109894e01241f8840d020f1d943d6410188e2117465a90cd195d03c626a84d319760f7465b404f80ee347200ccd431f663244651804f042e0062065c4a70eb1028e6c28bdc8103022c1468655051e32ec04f82d30ead01de63e8129196e042406d80d701b2056c0868bdd194a020461280cb0e8201dc147829303fe328c63081dd04520a340d381191cd501de065871101ae036406d815b17ba041c5c3803d00ee043c65980f11d9e1d240518cad1962126c82440cb8102309406b80d901b6056c5ee8107170e04a465b8db30e0a313c0b6817318a632d42a68caf07ae4aec109408181ae036406d815b17ba041c5c3803d021a01dc0948cb702121a5c34c810f1966034c091852318c2077404080cb04461a541f781010c0208e4309828f195a129c76792e70819040608480cb0446035c06c80db02b62f740458107170e00f40868ca5021e32cc0948cb709a631044bc8703058a0b1c160870f195632ec651836f051a195414787491961032e06b80d901b6056c5ee808b020e2e1c01e810d194a043c6598129196e134c4ea8c91188225e414b8703058e0b043878cbb19461d2433c4081821a329406b80d901b6056c5ee8107170e043c659805f00c227546488cad18820a5c6f88ece80ef04a40848699021e32cc2c4808100ee31842d186d70b5e04045ee81a718fa3094083810d194a032c02f806113aa324415e8cad052e129c4e540cb82121624040807718c204045ee81a7184a048c09485191ce901de0fd8931021202040d2812d01ae066c1ba8ca3011e14c465582cb025232dc0f182e9052601dc2e98b8680ef043c6598129196e134c08486970d3203c403b8067007a4dac0be8d7713aa32c42538923195902060878cb3025232dc26980f102022f740458c7d020e04345c38ca500ce00f404085e107ae32d465780cb0a9a314c17592fd18c207fc13e809f19561ffc38642eb807a019c04587411b261c143898e4518820bac04f427d821a32940838b87021214c40ff81af103605b461240cb82520f5c6578cb7021e32cc2f08cb503c21534629408198fa0434083810117ba04a465b827d019602044388caf0427084c658427d81e2043c6598129196e134c0808bdd18fa041c5c3810d194a171c01e87f50fe61c143878c4105de027a129c4a724421bba11fccb5098e05c20ffc1090d2e1a6406c828f052607fa094c10f196604a4656823f0ba62e1c97887011b1a1cb43d592bf195e155c629827d1cb632ac6309323184a31f429185890b3a1214658423f8ba604a4656810f19662e1c11f8caf257e1edc387804307e218dc06d80d701b231f40ad8bdd094e25ca11fc5470aae05c2094c10f196604a42688caf089e32e40878cb301b603640698c7d047e1f1a0ffc7b5194504a6084810f1966094c0948cb50a8e152c6578c530682119c5c3905918fa34cc2f88e5b18c214c41b881ff24bd0d062338109170e05b46128123100904a612981090ad204a45c3855902e205cc63e83411b063092094c56902121a5c34c80d300ae04a42b183fb06560d6c6b7412982121a5c34c83410252155c914455984a62e1c13ecc7d0212036c06b80d902b62f7462787010e5a09f46298e5b18c214c41b881ff22e909f6084834102523a92129c1090d2e1a640878cb301b603640698cab02022f7463e8107047e2e1c65282c504a632d413e81db03be31846298557195e131c62787011b1a21a495d83ef19620754491849b0f05131e0b98ed5184a0c44768427d970e00f4652808b01e2131c70842539956034c06d80d918fa08fc65282c502022f740838b87007a019c045810901e2151c2a58caf18a6077c00887231c2205b43df89d5184a4aec11181230a8232c2084c10903f704045ee41098ba62e1c0848cb504a6043c659827d195a07ec0b890cd0efd07ee13e8cad03f6034c06d825301b231f411f8ca50ba62e1c0878cb3189e3e7438082930f56328c33b8cbb0caa31dc658427d83f6034c06d825301b231f411f8ca50ba62e1c13e8f9d052e324430986f2896f133c658427d83f6034c06d825301b231f411f85d3170e042465a810f196605c40b98c25023e15642a88e410d2a1e0a0fdc0d301b6094c06c8c7d047e32940878cb3108a126c129810f1966127c65884a7195a0ff40ea8c6125e60d2425b80d301b6036463e823f194a174c5c386551946) (ReplayFast.packedGroup 6 0x746598463026631f465a816f18a6348403b81e720ce4b8c656800b17ba074c0938ed523a601942c4851f08ae406c657908f132e32c2005c01d196631f401581bf184a006424d84b5097a32c465683f300162e1c2368457196a32bc26b8dd71dca1eb2005c01d1966006425a8cb1093631f401581b118c206fc6128119038e06940b6817318a632d462d80e30a964ad475b8cb71956329426c858b058a03e4005401998fa00ac0df8c2500322e1c0b68c5302e632d400e8cb308a6079c049846b1972013c0b083030c42447c5cc8a20809f00746598c7d005606fc6128019170e05cc65a8453195e117c65683f108d632e40b68c530a961fec0d88c6101c6079c01f808d0232024c652860101f21b9c7088ee3057e10143104019809e31f401581b118c202340df8c2502320074659807700a2118c236846f08ae32b465a8cb9195e14ac03683f10032329428684e90cea32ea027cc7d005606fc612801d196617f465a817300d100ae00e8cb318fa01dc6c28b87005608242fe8cb502e205cc0278c24805736145c38067003a32cc5dd8cad18fa075c0f281eb03d2079c6308cb71956314c046816d184a3aec28a8ca5093612d407c82c519620fcc26c871b0c75007600e802b00d336145c3402b805601a400e8c7d00ee020410485f90b6a32d42708904810300ac034801d18fa07a40f3810f18a6082c0b683e51d8a3092015c07700d231f4040810f0056081a087c01d1b0a31f40f38c5300d22e1c0b8816d184a04362bc814e805702042ef8069005632bc268801d18fa01dc0fe809f170e03ec08686ed235e126c02e84fd04d632b2086c07718fa01a404081fd218d027e86386f6810300746c2802b195e31f403b80690412079c62981e518c202340f48cab03ae34dc105894f09a201b400e8b8701f605b46128ec5194a19dc1628cbb1b6a19c46d9939680d300ac65784d100da007463e8077034a06fc0d881c7184a318408c8069170e03ec0b68173007e314c65a81e70102083c071809f195a0fc42a58cb7021a32ac218808d0f6e36cc39f8db51d3a062415f8cbb0b16056c2778cb0821b071c95a40e383ba152c65b409f970e023495a8eb719563294162936b091e1802040c01d18fa06fc6128069170e05cc7618cb480d3361400e4057995e4aec21b8cb109121882015c01d1b0a00aa027c0591bf900ae00e8c7d009e30946b881bf0a2a01dc01581e71b5637bc104402b803a31f40278c250a2a35c40df8b87005632b402184f700ee314c0b887f908b232dc65c81e100ae12ec86381e503d23184655808d0f8e36b41538b9905961c7202bc059037e14543ce84c2809f013c5c3402b803a31f403b802b184a013e0b681730f0e314a015c515037e35c426090c703ce16440b8401d97ba31f404081e518c2027c02b8c53003a32b45c3817102da309429c811b03d232ac02780dd01e201a407b814f034a07e4378802b1945027e00e8cad00ee1d12040c05718a6013c00e8cad17ba31f4040809f196a05c45c38469197211440718cab05b20f3c1da40e3995e3f7c078806901ee022c0ef80e3196e0f7465d862112c23a72071ccaf01ee178407186351239038e3398cba813f0074656804f00ae314c63e807708ce2e1c0b68c25013e081c40981c10386399a04fcc7d003a32b4027805718a6119c5c3816d184a3a7c29c8061013e0a440aa409f809e31f41f0805718a601dc00e8cad08ce2e1c0b68c251d3e385c104408198fa3a7c1a5405798fa079c00e8cad00ae203461280810a9a32d40b9891e81032f7463e81e700ae203461280451daa31840d3804f02d600b407880f7195e01b40408d811961020663e81e7101a30940228ed518c2069c0b58115006a007c0198077013e32ac0ed86f119460b5404084db0d26081a04fc1e702d600b41e789df02c9015e0278c7d1d3e043c7ef8bdd003a32b4027809f021a069461280450f3631f40f3891b0626048c1fd854d01c632d402b8173170d048e65c8fdf00ee32bc6c08cb10796150402b8b99170e3e3431082db09de1c7a087cbdd003a32b4027809f021a0694612804501ee022c63e8469170e019c0b98cb50a9a15142a58caf196e1fec6c08cb101320ff40878e9f1956038c0f182cb00c61f0414a8f84821f06945ee8c25008a1acc63e82d51f8e043c09183cf06e6189a091ccab21fa078c040410f8e6e0b540d28bdd184a011463e8c6103a607742db8ecb195643f4040410d984a31f40f38e2b2016120c15988551972184c393817682132e1c01e806107fa0fec6588caf2676350204fc01d195a01843cd804f18fa3f7c04f8037020235042408742813f018474f80e2809f013c0d28bdd00ee00746568745170e00f4652809f192227547258df126f5027e02781a517ba01dc00e8cad0e8a2e1c01e8ca501ee018c30988250e061c3c47c809f19460a3c6fc404f803a32b4652867f197211940274101823e2012027c0770e8a2e1c65a817102e64c6c612401d97ba129c20384f718fa0074027810901be3a7c0808de6821331f40788b8700ce129c74f8109051e3b3c38b87d71062177c42f83e107b2043471581e718a605c40b68c250a6e1b62086c2f718fa0f641f0828f1d9e1c3465580f103f20be408682d319761b6470b83dd09de06d46128cb719623934630410d995603dc0458c7d00ee)) (q (ReplayFast.packedGroup 6 0x2c03b8c53008611542378caf170e049400c92bb17ba1eec2708d330936396c1158c6118fa16240f280ce808732c40258cad00860164029805f17ba2e1c5cc930c8087314c65880690016010c22b8caf25761eec6998e5b18c2038c0a6c1af18f9038e005806908ae32bc95d87bb1a66396c63080272239010e6298cb1009632b4013800b170e010c09281290e021cb472d80e282532e1c0058083189e18045cc8dad17b904960258cad00160694476810f97ba04060df8c7c809701a4005846308962e1c657810118a6012c658801925762f743dd8bbb1a6606dc023404b970e32bc02580928203009c0804069821e32b4659802718fa0404629806909a2133c6578cb1089e026465c80f10f8d0406030811f02a101a663e810f195a01840138069195e04040ec8c61035e4472034c069196e07ac0878cad00c232cc005807707f611442788b871fbe03ec07782bf1b12318409081af1da208345808038820332cc0058001010a1c04015890f170d02166c6872d086200540af40098012121a034c027010a314c08f810f00d1021665984d3020232d42f0810f195a04945c38085029a31f2092c10102ae17040878125195902160058129010a23dc657414d83c2002c39687f11cb6171c63085890a45021607d85e10e021f8c042864b0aed04a607d81e100022224876412588a2157a087cc7d00ee0494659810f18a6101c0058e5b025234cc657870725e22e1c22e8614821f01dc0f380870412043c5c34101820231f2094c329257d04066598027001601dc0948cad00c2119c2268b87195e04043fc814d1a3632dc08a8c5304ba42d2080ccb3170e03ec657800b034a06fc0d78bdd18c200f462787010e061cf438780a11f16126c65888050202045462981d91112062497a8cb6825304a46f48b868253009c0a7810f801606940df810e824b31840d782608247009c0a7410f9d562f72071d11d18c1012e00584bd09622f7400c8cb0804f038c2bd8cb5004e32cc294800b1d1e012c65781230292051c5ba8469082a2e1c82c8d330fca15cc2f08c7d196e14540f581af17ba318400c8e5b1962314c04c83c9021d048e013857b01c6012c6578e8f196a32cc294800b00ee13845ee8123195a11a45c390590fca15cc2f08c7d196e07ac1044123a57e012425385da80973a3c6598529001601dc22e844f170e32b47a98b7500864bc42b284e10e0632c438487af0095038e2bd80271d1e108c071410f893229240758367101a157a071ccb51966002c656847d1ea611cc2b28cb1093a25142f08c7d196e07ac5ba9258812b381c5c34081a5e212741f988530e05009e0408027196232b41f9852900163acc0e48bdd0092128c20587ad0f66363438592bb189e32bc22b8b86804f009c049c0770125020601380770102024e271850c8103118c5c38027089632bc658800b003231f428a8bdc809f4cd42ba4027804e1e22025c3f30815011e72d8c60804f126c294800b08da14e45c38cad008631f42298caf004e1ecc3858c4f00fe2f7407c8ebb194900766c48c5280330fdc26b9077189d002e63e8019170e012c0b88cb502e630946c1811f03ce007465980770102140c027800b012a06bc1d4819a8017011c6528c7d00322e1c025817103ce007465980810a0601dc027823d19460b042fa8cb70bbe32d40b98c2500162f74079806718c249940bf8cb104da2a0a027c01d196631f404085f5196e14142ef8047194a00645c3804b02e232d40b98c251b06047c0f3800b17ba03cc0338cab123632f474982c5009d020603b8c7d003a32cc0058bdd00322e1c025817103ce32d40b98c25008e32946c186b3023e082410781a5035e0ee46308081195632f464283f51946250423b8e8f19763e1c64889d504cd020663e8019170e012c65a8173184a01dc0b881e7041206bc63081c3034a083c6c1811f00162f7401e80f3003a32cc1d285cd0ed232c46878cb710760494034c7431959011e63e8019170e012c0b881e7003a32cc03b80470a0a140c1398e9f003a32cc63e85f5196e177c00c8b87009605c465a8173184a360c08f81e700162f7407980671956246c65e8e930596013e11f8ae50aca31840bf8cb0808f31f400c8b87009605c465a8173184a360c359811f03ce002c5ee80f3003a32cc03b82091d9606940d78cab197a31841fa82731282328c74780471f0e3242025c00b17ba00645c380f300ce022c00e8cb318fa01dc2fe804b04121fe40eb81e9195611ac229845f197232bc3fd8cad07e210c46d987bf1b6a1c2c16282cb1882329439a8b7e80970074659845f195a114c65783f108d632e47ef81a518fa17f40058bdd00322e1c079808b00ee013c4128c41194a2dfc42f8e9f00961cd40fc8cab18c20b2c0b081af19763094217816d03c614f2027c00b17ba00645c3803d01e6007465980770e021c0c6c6870f1ee6028465d849b09d21432025cfdf195e002c5ee8019170e03cc045801d196631f442f8e9f03f232ac0b081db19761884169843280330074659846d003a32cc63e80190bea32dc65a8463195a115c65792c10f6e1ebc6f48e43184a012c648402b9bd231f200ccc7d003237a46124019996a00746598463195a31f403b813302de314c0f38d210eb6006436985bd005632c443085cc805732d40058bdd094618e436489128033) (ReplayFast.packedGroup 6 0x2ffc69a92c0812732bc65a8009184a002c659801501ee06940d38c6100fa314c0088095196e178404940958b3a13b4698401189a20024612800b00ee177c0498cb70b3a0cdc2fb85eb035a0afc00881df0db20db4655409389a2078404a407d83ca4adc6938d21024e4c7c79c4073970e03cc024ccb5196200246128b87007e019c00580491966178403f87010e0e1f9403e8073012501f63f88d8d09a61784658800b09d613bc6578cbb0ce64dc431488690aee19a435c85c507f214ec6aa4073996a012465985e1170e134c0058009184a00fc03f870b0fae13f424d90490b1201665c38cb519660024612800b007e01fc38087f10bc2134c2e24049996a2e1c03b84e3009214342718009184a00fc0058077093612d42598bdd00fe016438081a5034e1e5c3968c7d18c22ffc35d820d18a60afc1dc92b50c1632ac1b181e30731012628285df196a00246128b87007e002c024807d0e021c1c39687f10fca2ffc629807301273dec65640738bbe2e1c68685890b8202640048c25007e002c03b84611972112c65787fb09be171c65d81e31ca232aa024cb8700e611843008b9908960c0c6578bdd0126012463040738bbe32d40048c25007e002c656852b25dd00ee999807e802b002c00a8073170e206c147803b00c6032c65282931bf2328a065c077250900ee147809b00ee00ec7d3829480e732cc00a8469197219fc6528d430c2d015e2a38047196d00566598cad00163aac5c38009184a005465a805708b632ba02bc9710ddd005637787110e5203dc2958e77002a032a022c09900123094022800b189e016424d856503aa16240258c60808f0024612800b0a9a011a01dcb871922002c65289d51f01004e009844d0075004e25c80771dce0024856807709723b9c00981c718f9004e03b805d09720ff41bf88f300ae32cc65a80991dce002c00980cf196e178426980e302f619646fd807312b5038e65b8009184a002c2c48835169e2b841e48c52819f01dc25c8fc907fa3b9c04c8009001607541a492f318c20e6c34481bd0502407465187150a6624e2009c07709723f2477380570a6a0dfc005811d002637ec399895a80af12e42718d0d08c2185c28688b7126500ee65784b900ee3b9c7e48009184a002c233845f08ca2e1c6598cb9007e03ec268927300fe00ec38081151b1a033c02b8c530a962d3a068c099001601dc045844d08ce117c2328caf170e20dc6598cb901f6313c26887011b1a10c421b80150c42033c2778c530a9632dc63e871f02ba0afc0b18caa819f002c82c8d33013200246128077264642d463e8cab196e0cdc09e82d9109903160458009184a002c03b811703c2361c15f86bb18f9012e0048c25034e046438087030e7a1c3c0c48009184a069c03b81dd03b632dc65584ed04f2059402540a18b12343204ac1170b9642d2049c4e30bbe026403b8c7d03ca1aec15f809303c632ac16f815d0cb1024e04584e3013201dc04980f5194a05841398658812713740368db501a236cc2c492c11a1a32b2024c009184a177c0d38069009232d2034c009184a046426e800b11ce16246868cad00c34b049068e76808f4b0c6294043a5e2382445540098012010c01387a1029d00ae0058018801300246598463170e010c5dd8bdd00c2002c62787010e0e1cb43f2802b0a52054c08f8121008e314a015c093196a009c2ef800b0ae500260048caf0086002c03b802b0faa1c149a58cb100d22f74627809480d312e4270402b801232bc0498cb509a213dc01385df001600ac5c380fb00d213f45ee849b189e1c1c23d87e50c2605dc2bb4009923e00242258cb2801300245ee80270142126c24f8cb1013213ac2b280c5197619cc47b40c589ee01dc2278cb90cfe329416d80ef07fe380a050c00b189e1c2c3eb80f3004e177c27e84d5099e32ec65880990ef632940788c7c8013010c005807709c22eec25c849b196632c42678451170e03ec03487d50fa61c143e1800900fd01a60218bbb196601dc27080270bbe03ec0344093804e0434021c043021d021e2318b8680d3126c25c84b709f9010e0218c7c8097328c47c8ca4808700ac5c3803d008632b403081a5004e002c0d78c610096314c08f8d8324ca01a4659810900b2127c658809906ce0542034c0f300ce177c00585f51a1a32dc658801902fe162c65782bf10a213940ac404b823607640058e1b170e002c3808c4e8087010c079802b170d010e0d280270bbe010c65a804b08da116c6598caf09a2094a025c1a500162e1c7558cb3009317f463e4043834a01dc0218c53029a012c2b48049004e002c02c8eab11da126c6598cb109c631f42fa8d830d66325493285650ab9012e0438b868087009c02481a50016012c3dd871300860284657849b094632c42b28589029a31840ec82448097002c6998e5b029a3182021d2bf258232cc65b85f518f9009e005807700d2012c656802702460694021849b096a2f740248059170e115c0438caf18a6024c05087110e1a36844448e5b0d6232da049c0690016048c0d280430936009c25a8bdd009632b40248059170e115c6578077010e314c0628e8d18fa1eec0d78d33008d016662780f31d4d010e0348093004f010c0138bdc808701dc021808700962e1c6568cb107e6002c07984a320f5009e0808059004e346c021ccb100d2)))) (q (q (q (ReplayFast.packedGroup 6 0x35ac5c3402b800232bc63e801119620024612800b008632cc0158d21170e00fc07d803a8057010c6598c7d0002079c6578011196201dc2ef802b008a2f7407b849f1a29011676c809f09821cea015c043196600446588caf09ae00ac5c3404398fa010c00485fd0bf6309479b84a8808731f400081e700ee0822015cc7d002232c40048c25001600fc07d804300fe32b438587d709fa126c24f8ba517b900060088cb1195e000495d801119620fdc26b90a0800300246128c53002232c465784d70016126c0008cb3005632b42518bdd008a2e1c0268e8d0f761efc699870b0b0a42da022c009184a045c0088cb109ae31f400580511db22e8c23681a518c232d40ec8e77010a1c92015cc53000232cc657804517ba021c008802b196101166298001196600446588caf09ae31f40048c2500162eec0d88c6103b201146528463170e00fc07c807f010a1c02022ceb51775000624d8009184a045c0088cb1195e0fdc0368c7d0122002c03b849f093a2f74656805d174a3f245d181a518c2076402280fd194a0a9c1578ca31922000410b84be808b07640048c25022e32bc63e8011196201143978da10e7e245c0c482bf0b1632dc0f5815b09ea32ec16382cd194a0a9c651404583b20024612800b216d005e08c8c6080273f7c03b867f0ce6329441c8cba802331f40088077002e2f7400984e3096a17f428640139966004c656800b008e1c049788045170d011e0098cad0022363439692bf00ae32ba022c0a3002f004c65680110012309400b8045195e11b4659801501ee129c95f84d1034a069c6d98c610faa0e5c17a4045802e116c00840178136004c656801100162e1c07980170a8e32dc0238d330225005e5c38013195a00440048c25001632bc4a387011b1a1cb474680cd0ff642dc29040138022004c0688bdc80230124025801108a232b2008c061034a012400b8c61008a32dc0048c25023200445ee8cb5001639dc027872480c300445ee804900a2011465b8cb5001230940058077016a12d425c8cb3195a17842958573001230943f1804f8e5a2ffc03e404b80222f740248051196a00246128077195e013c05a849b096a12e4659804b1959013e0228cb7196a32bc0048c25002e318408c801117ba002c0d28061002632b2024c045196e005c630801117ba32d423f8077170e012403980f91966329427184b5054a0c0c657804f034a4ca4034404f801230940058bbb02ee32b4295804f258101160088bdd00ee011425d8067016231f40f590c680fb314c6b58c7c80cf00246128cb500222f7402284b9195a14ac02684b51966126c00b8c610232002c03b80670166069473b872b0f661042033c009184a32d4295804d001601445c392f10e061ebc208404589da0024612801718c204640088bdd196a002c03b807d195a011405c80b724f606940118b871cee18fc24c87250182162474340458012309403e8cad009a005c6308119011a00445ee800b00ee0a3c022805100b62e1c648806718fa0cdc15f82811946085c13d87670e0a1bac97883f10c7a32ca022c07d195a0024612801718c204640088bdd196a002c03b80b5034a39dc3928c7d038e06946308099001201dc1cd833705020114651407d8022004c5ee404b820e375a022ce99195604f432c401780222f7404c807700fa32dc276859d03e203bc00b81a5217a067c00f812d01663bf409e901c802f01146598cb500222f7403e8cb709da16748258cad00123094295804d03e201dc04c80ef0016024c62981171cee1c9439587631b1a1ecc95f8caf0aca126c2058017012a012c0d64095857e0d8c144827f1945024e03e8cb70b3a13b404c8077024e068c7528311075236f203ec01117ba012c049801117ba11fc0228cb300e632d42f085c10012309476c84b9097632b4984852b1366181430186db00fa26dc4b38c530c96025465c845d195d024e0088bdd08fe01146598073196a17842698009184a069476c849b097232b4026852b012613f43ea87b10821024e0228cb3196a00445ee81a508fe01cc76c84b9195a0024612804d09361bdc2f084d302f2002c05f80bd01fa31f4652807d054e36b46298ca31922085c57085130e6101ce5c380fb009101160088bdd08fe01dc25a8045196e01cc2cc8093034a3b648748b87009203e46528c7d1d6e0ac42f9820c8127024c0f28c7c812701cc2cc80091e9201dc0088bdd008a32dc25a84e3196a11fc61280931db202d48748bbb23322e1c024801f195a05dc07c819b0a5626dc65283831d7e3efa049c01100962f72039c01117ba4abc025c1b118f9011625a859d03e207549578035004606ec1d880b71e0e17a46e1401198fa32d404c8009184a002c0498b8701e6313c0088c61034e18fc0258015014232b2008c093170e002c65a8045195e313c38187af08fe01cc65b8009184a16740088d0d195a0fc4316401188fe024c0398cb70b3a2e1c0228caf09da03cc6598015034a4adc698801118a5011623f809300e632dc0f58077066e13b45c38099001210040228c610b3a031400a81a519ee06740cf801f025a0a243f0812e818b17d484740458802002461281a70089024e049845701261144275809b001230946598015034a069c63081e500fa314c0628cb7207a167419985dc818b03dc26980c48127024c2318684812b) (ReplayFast.packedGroup 6 0x53436d8587025216dc04586bf1a0a07141c6813d083e001409f88f4829b1b6c2c381290b6e22944478d05038a228c20f88ad0d9e1a7c045808f029702e43318cfc827b022c0478849107e211c88387910ede02e209dc22f110504262c081088263404c485412f8956007a093c5bd235a132c0578126825314143cc4125874a1fda080c101153902d6211853f0c36017c2bd8f5316ea3a3c04b8517068a414c08f8125016a159492140b5816a15ec0948475088220ba094c0b51cca036c417412596ea14fc2bd83451ea63a3c3358eb3024a14fc0e4931d012e02d432b8281103d04965ba853f0af63d4c30d82a31a863a3c1a286c50cb9048601b82830245025e8148313062a04840928097013201fc0a540978cba025c164812520520c4c18a865d012e00e41868445088e20aa093c0990afd049681b8121a25e0482091c6590a5e1972090d02906263f7c3f384150a7d01a60b3831500661acc0348c8e82373fa430b41178da2357c3c08309064627e41178a3a822b109c20b835b0886193c128898a82271acc22180a30c9e45a400a8417084e09440088d2f05a247ec069850c821f018c02a8474821b071c400410b87420de2084c6dd0d56194c3634107a2963fd2080cdcb001d03f6198835c81f7196401789c30cd903e64d0843511a2196207ac6151e461acc33d8301007103ce34580f190aa1ae2076c6a71a9e206480491a281cf1a7424d880702ee353c8cb40e3845e238a068c131027604fc4af40bf8cc62d4437a40738b5602fa00fcfdf00e5005600f8014819f16f41cf40cd8e422dca065c4230f7102ce36f80b2818b4a0c2cb40c18d5e0bea05fcfdb13fd02e6331829c816b15ec3a340b381ae0fb2051c2590c3100c6939805709f6262c18880308143198404d409f862200b42ad409b8d3a0faa04ac6a112a608bc8a940939e0e08c412180ab005a05ec80740878d72205c40e80858eda1bec677824b19f1020e116803a8103105c807407f8a2e109203ec0ed093101de3508663105901ce016823080db0bbc1788a02801f01cc036800f14e101b6036807380122bca036ca7100da01cc4cd81a910aa29c47478ad90cc20862039c8dd00db2c9c5388e19126d003e00789f6803708b4459400f954e4c5c41087a9001e2b441c88dcc801f1ad449b8aa715e64c5c40b8779239a28e40368af11ffa266c007801b045a45cc09f9297164d01b65798649154e249401d406986c20d42004c6530011019e2da8f1280c328b452680e70b710176108832280b3050c2dc4057a492185a028cabd141a2a4c8e68a4a809f35b46fc90f4809735b424c404991fa2e4a023c6b324ad011614391be8087269c4c540418566229a01fd2a90bcd00ee89a8176805b090c11a82370332125c01c402b8a12359a00ec6431eb900663508248802f198c350822f0b9d004e2da81768023185c30a801100aa347406980d905ca23cc1688221005d004617288f300aa002430a84510842108c23380150026005c68e835f1386004200bc46708c62cec02a8d1d1a86390c06d89c3130a129411983388027015430a845108ce0054211846305ca23cc0048d1d1a86390c4e1801316760d741f188011ade1b9419c84a4802b00b4019867c8027015468e89c305ca3c8c1ae8011802a337c49f400b8c8e283a004c5831a5234ec35586dd00160024967816706ad002600586ab0b0634ec94980090e9a185c172847900220b442af833d1fad002600592930d56160c0098009032e1d1430a40098b0634ec3558d290016004c47986d50dba185c02a8d1d01ae036c085816b08e60cd421084170012494442040138016160c23d88f3252611e42108861103e1aac00891550a3e0aa2008c479084211ec273850d01a6065c16885511a56185a005c5831a521b4c355800b0022140478a8ed50016004435585830a0234ec19a92508023110422186150c0e2612005c6170a9e10f435585831a7634a436a86dd0c2a0026213869b242a0d5c495835a800300040058cb68003005c6568001089632cc0088cb10012127c5ee805d093631f45d18c61002a2e1c07d80190b160162005cc7d0012126c00b8cad0002112c65980111962127c5ee805d001600545c380fb174631847ef84cf00ee07ac27880ef0aae0afc00e4009801600545c38009184a00fc0008017195a112c65980fb00fe1c2c3eb80111962133c2278cb9003232d463e84fd0bc232dc0f58012802f006465a8009184a00545c3803f000231f40088cb1001614ac0408cb308aa005c3818c4f010604a45ee8eb50c01005e0048c25003232d4295800b002a2e1c0088cb107e6000401f80811966115465c8041192231f403b87af1afa102c24d84a317ba46640d281b1002e39da00cc015170e00040088cb10016114c2268cb3195a03ec24e83f320f500560008451003232d400a8cb3002232c40048c25195a01341f9849d0a56102c3c287ac8033116c000401588ae000663e801119620024612800b195e135c000802b034a005400c8463195a11b465a8e8d08de1edc65c8d7d1cee215408a81cc80332e1c0048c25002a00ac0088cb1195e31f4005801925762f743df870b245603e475a8ca4802b00ac63e81a5002a2f746598001008603ec01d4043802232c465792bb0f7e1c2c0158c7d034a00545ee800100123094005922b0077)) (q (ReplayFast.packedGroup 6 0x36645191a3117902c63c68779011a023c345836b063a228a029c0b1016a014a058c0b10eda009c045808f0172223a058c78d0eda009c045808f220e036405880b9112502c605880d900a624a424d878d220e14a43bc8323026604a2058c0d90f1a441c0298779119a048444980b12346025c45e41218eda000c00d815681b3048406c800300a605dc3bc876d045a468c8e188bf02ae2242090c0530852014c3bc8027024208b41918133063a1a4406c876d0116023c437813d1132475c442413d8fd20234048859282433cd402940d98ef2014c062c231045a0c8c18e8133060a0314050c01f0ab5014e3c6808900a6028406c88e9029602ac46940d980a6024404687e91de202843c68005018e01e411880ad81b222e2002c8a911d6441c0024079818e08d411b8089015601e409e857d042a199481340a1814208b4090800d015904863b680270116023c44b829905da220a056c89500e3223c048808d0fd23bc444c878d0e96022c8838f0d112601c442e40a18fd21e343a58003011a0244045817702420036045800d004d014e41087a90006126c0ac805302ee024404687e91de21e343bc876d0e96009c045822d02ae226444791a3220e3c34448889310862172029c49b015a08b424d878d0ef21d2c05080532346441c0a281bd1179014e3f4878d004e0224047889f00a633cc01688a2814322e400188550ef20c7434780a082b3126c3c687790eda000c0448177045a055c44b88ad2346441c461809f11a5055e045808f0b29054e0d180150615009e001802702ae3fd435c8645120e21e43218153011a023c30b822d1ac2190c02b861705ae21fc8b48123044a37e20abc8b900061a9c465815700061a94483802710aa1af446f831110b215bc9ac88f482af023404791070f261fb46b0822d0006054c0468091116623fc77888f482a7000c0a981570d4e232a0abc00311ca009c046808f1fea356c35c8879200e08b44368d61110621fc2b58381107a221a0a9c8b90d6e000c013808d011e223446f8d61065e08b41968906829b358446f414ba20e22b206cc78d0e960234045910701b101e63f4878d011a0244029814b220e01e20a5c7e90f1a234c8838052828b023404588631e1a230a03ccef111ad014e046809100f1009e472802700a504f63c6808d011e04f444f830f1145014e02988b8812706f40498130819308c40cc80811291014e06488170f9a1e348838145037a014a0a2c817027a1de404480ab046200b411691d10ab504f63c691070ef21d2c001808d011622f443391a31e1a08b445988d282630a1405580fa8253233406288d281b33c3443340c9811a000c40b87e90f1a1d2c048808b0192224406c8177116604864478897220e3c34778889310ba01c444c40d9902e1de411691a3111d032633188170eda022c047829f017b08b405340b1845a02b60bb8002814f00ec0014079915a3bc4458402791ca22e440b878d220e009a029c0c710ee233477b800e804f029446f4003800604c44728ef50e9e1e9c839888c8007000c43a4005803e2332001c90b026204a400188e5000a4404045808f113622e4350814a800b0014001807111ca240c44d80910116023c05c87710f9e054a006c08f0eda02e2002c0031136237c046808f1172417c4464003837a000c04680911eae02b2001c079018e16c4053838b1206000c0e888ef0b36023404584f9092a25045e6400381220014053808b17ae3b440018026800b423c01340038b3a02240458091011e029c5f28281079a0a0c2d88d090326063c0d28003122a001432d881324264b6c5f48c0116b600345fd8063007229dc2df83fb0c3e2ff47c6839304de2f7c3188c04801b02f400680910116051460186c317e5009e0c98f570b62029c04480270d120a040584027a06216c42ec851f0716029c0c787eb1a12064c7ab808b01b202c414186551066009c48a87a524260c6c0648053024103264d38053866a2f9c5fa867717ed009e2d885d9206220cc24b8089032600e428f80d91a12063c768805f00a60c6c09e861f134e022c86b8343004e2d5c5ed825f019104f6045812121ae2f52090d24f0d861832058c38b05760ae47c387a4815b237c47f88f51de21fbc3ca91071171029e05880a7011a024448188ff11de3bdc7ab87cb1dfe23d2053c0a70b62240c05680b1024213e4477412187160234048808f18de318c153865520c6319c63a867518d61b0463940ad98721da2053c121027a063c05380ad0cae1974141855500dd04f60588091011604f4481814d0f96054e78e88ee829b23fc3c58d57011a024404785931e4a237a09ec243024304f484780ad016204840378495044620ca090d08f0162048484781a30aca1aac84c8567109603ac86e4121816204840568089031a06445d98038827b194c30b4129a5ca04c409486510b0e1afc1c2814d02a6055c0dc8159159a04f20acc385175e068a0abc587070a19440ab927b1caa3d340118159175e1b120acc08d0122317209ec865027a24ba0abc907011a022c0478bc50b36340432a8bc317a218ac3118bc908aa2f3a0a9c50301121afc36d808d0116023c0e281b302b22f1416a8bc711360bc4472414d8d7e0e1448385b70db60234045808f25c2180c2f28201038a06cc5e2859b0aaa34045e88bc30c562f245d785648253) (ReplayFast.packedGroup 6 0x205c3bc822d015a0c8c0a189cc80e7029400d4045808a031c00d801310321a74039808b100e282a039c045143e031c0bb8237046a236c0394045943e006c00988170ef201140bb8aa5045a02740419251060a0c744f1409d954a357400a40838036004c40b8855022901b61c285ed1a91011650f801b00da0e14282912722d244d411c8df9008a00ba036c9dd0d3a006c00988190dea198c4e840278106371a00dc06d013a009c00d8203143d006e013809d13c6093c00d8e8f017d006e00d8176817f45a421091e310b603446b14027813a01b40138a1f070e37bc41e8177011608b42d989e30d3a093c18e8d4f100e25944f9839d1409009e04e806d245e2a7400780c702ee009c503409d813a01b450f83811bde05dc05f822d107a022c4f880e7266e220432180c4813b01b40648a1f070233ec0bb89e30037282c8d289d113e225bc04e801b1046228450840c980da21dc50f40bf90f648bc064807080db02fc03680ed018e06f48f489e31416197c4fd40ed92de01b40768449025e2772076c69d13c627c4076801b1e8a2844505814301e21be44fd40bf93ae279c01d822d266e051442b406d8d6a0d644f8806d13c5021e43688b3045a021a036c2fd0d3a03b44e8806d017d056e56d8dc7151505662d0808a82af004c4d441238d3a498c40140378b763a3c2a18481006e048a0a9cae722da2a52068c0d11219053609f836922f5048e1108122829716bc04540118012015c30b8df90cb2199c37f82ad02964b640088601154a01b45108b511015052e02b86171bf2196430a82ad00022cec96c861d199218945118cc308a21802037cfdf00de07dc6b7901d01dd051647980cd819a2e3203ec1231f4601f427f404f8cba048c1fe84930046013c30d413d870a0c441d48377254e0a240c680ee803721b400d40a783c61374053413b8502493415c41319fbe0e0c0de813080e33f7c038401b80364cda094c48b04960a6a058c6a10cc2244401640438d6a0d6400080b10085048618b87dc8237004c40b877910aa05dc11680f50135045634e880301360eca083c0ab014102c60588857266e261c55789e702861a94083411382861f6207aca271b8e28da079c0131349010e02189d681e33f7c0f740e394ca09044f040d99b8e0ada062c199068d02f618880a081730e1425740b18162002458140b1807608b455689fd0c964cdc53c40818cc6038a03dcd5f0d221e7a021c90114b900fe331807a802b004c40b869d10061b3401f401380260c9c00a88550d7a15a4089401590aa1af41e380f0802703c435288550d7a231c22180430256004c42a86bd0ad200ec00a808112562522021c0f10d4a010c0588a57015a00ea058cfdf01470454807404390aa1af42b480f10d46010c45d8443022a028a021c85514e5004e00988550ae21af2009c8550d7a15a407886a50d46004c46384430086193c05184270236094407a404390aa03c435286bd118e103c04584430ad2029430880b11232060c2b4814f0952054c60640139fbe215435e80f10d4a231c327885501e21a9435e88c70dbe215435e85690086004c69c4043a3f219bc808844304a20b948fd8adf026a018c2eb8169008502c6574856f127502b6116866310aa026e04d86870d1e36da001c0030c1d029e0018e108123000c375406d80da290417989d0811f1e2c6ab8180811b096c678822721bd02260a183bb064101e623f90d2807f022459a803f20262c2a01fc0031532022459a86ad11f6194c7ab8951251e2c8c598813f0ada01e439c87a30ffa05d41e083bd007e179c2f181df058a134c3e4408b8112002459a4089953202344dd8089011e022c591892d0112023c99b8ac323920c8c2b4878110421ae4352821d02262cca046c089011a023e42a886d15862c8c43e8950811302249028a50811b0224528808d043a1ae440b87791032198c34e831d0d1e1bd2046c08914a2198c598808d11ba2c8a046c56b072a457c5da40898112192c50c4089816a2c8c04480c713760d3c1344089816a2c8c0bb822d011226ec045c143233a0c8c1a98fce811305dc1168b1b037a1b2c5774079827e255a038c12b026101be73982e70a3a250a029c61308e900b627c86610c36185c20386431be6062c7f34027845a1b2a00fc69f0da100365468981013a28b2002c85b1bb1000e00f8003000a205c00680f10d4a241c345916902ee23bc1168157049a22e200fc003000a205c00680f10d4a241c044808d011e226c45c916902ee08b404f814c801b22340018005102e4c5c4654005817a014c001802d000a00343bc807100de007c062889e803f1de4002807100de009c006805300061a9c35c8643003e49e4112406f915a468c461402780de01c40068027077202240f7407180a61de400180f1236622e2037c053000600b6016878d0ef2009c04680d91902441c44f402d816203c2002c0a7001a02240388079005a029c03c8091011a1fa4778800d0f1a009c1dc80030d6a022c11b8235000a02e42d580ad0716342408e806f055617dc0e8859d06c22fca05cc7cd0122022c78e890280f314a403c800c80e3024404687e91de223fa006c76d004e022c04780b901e6003444b813b11590036116800302ee003403840f38eda009c001808b011e22cc11680b98172014c3bc8003111e468c18e80f31121))) (q (q (ReplayFast.packedGroup 6 0x3bc40bc85ed1bf21964333894b147a371c5174023810a008400e80f3102e1de401d80051d1e08b4781402180062374001801110ee021405f80f3103a1bec40b876d007608b400a8005003604a4320803f1181004600a8005010a1ad401d80231ada0d64010807d0c860042011c01d00431ad400a808501e6207437d88170ef21db401d822d04ae001400d8359000204a40568a2b0482289200ac015000a000c0428fdf00762bb427f80230b7a10e4201848d1dd600841c48d071f0e019405780a91bf60d6c092802f01d20ec42158dbc8043021401d8eeb000a008c20180030b7a00a4010806300be016c89389b50a0e019407485050762419c0e54029800a021401d802308722bb47ef86b506b637e432c802f05ce011a011c005013900560028003002a008c459893d1d1e01f200acfdf004e22ca002c003007600141c285b70db206f47ef80691ada3bac036818d002a013c14582891bf2030c168813500aa08042ff810f0d8a13ca00ac5b7037a01b443b8fdf070a10842b0802b0a0a0ccc09e91271bf603e2002c03b0d6a000c7ef8015011600142b480370941005601d8003037a01a2002c085000606f40ab88170fb600147f785890ef200ec116801500964d3c04280290035012e0428157102e1f6c7f787790006006c2dd802980a219248e48a96802b1ad400181bd014a1b848f5818514860052002c005010a000c0de8157102e1f6c025803b055a006c03590c108fe101c026865d0cae0ad44178dfb1bf2207c266805520a200a4251849d01250016099805d00060e1409086cd037a3f7c01d806d1dd616f42dd82d11486001202ec05d0d6a000c0de8fdf007602141568385003606d436c8d6d0dc20f4c1ef80a5017200048f180211ab6205c3bc807f00a2090455f405d8d6a000c0de8fdf00760e1402e8d6d00e2341421090c52436158428386e11bf61f82038c00303221b342c4803b037a0e14027828b048e030c32185bb1486376202ec03b000606f41c2812100b901ae09985890d6a000c0de803b06c6069404290c1080e216c07988170fd23bc4758817903ba04640c387411b2601ac3708d05009e01c46fd81ca80e306f46828d6d10e6413456a406b80060e1409081bd010a101c42d80f3102a00ec052806b00aa08e2035c08523c61c4c2038615009a1444366804b00760ab400181bd034a006c35a869d248e000491c806b043601b423584590122043438c840907e22fc202ecd970395012e01d8003037a3f7c7078e23249a03bc0888ddf0d0201a4042804b105d000e0518fdf0136032c02e808500e2000c00d80c50f02208432580f2818b05dc11680d88137028c05a805d02ee08b400180a3010a01c404d80bf01e6205c3bc8dc7001e46742b5850f132902fe325801a8137028c042807100ba05dc11680030036192c079809b102e3fe4354405d8076028c7ef8e8f082625240558f5d0c8608b4001808501e6205c3bc8f2300b9000e051808500e200ec7ef80030026205c7918949024619842098a8e8007021400188c9003602fc53a86cf0c9a2a3a05fc0a3010a01c2021c35d0001000e00180a3010a0392001ce8f0146021400d8fdf04ae000c6f7886b007602ac079822d1042010c3d481a11b99000e4c18a9d010a028c0458fdf1d1e126c464801b0d3a299c54f88b5152e0cbc288856b102e1f6c19f852d015604dc0a081ed00061dca02ed1a31b8e0172056d1a31b8e28c2051c01b0c960214079881d0df6205c3b680a31d1e05dc01f822d0252026c51740a38036192c04280f3103a1bec40b87790eda00ec116812912ee28bc8ab8a4e813f1a6c2e4824324760e0c12182850b3d02167ef80a30109027600988170ef205dc11680f50236048a049cbe104c62faa043c6df0bf20d7405d40858076238410f88f280e724ec6e3892e804f35b41b3401b810a27c43538073007608b4013801b0d3a024c42d86b9102e207440c87cd0df602747478086813b27443318a0b16e2199c32b847f095a25bc034895c812702144f8803b045a006c2118087942215ac445408580e6274401d822d004e215400980a5102e20740428a0280e7009c1c18fdf012501a62d8819500d9009e03989e300d2021c04e802710aa401c116889c804f1af440b8779004d02764f1801b12c646744fa408780e6278c747886d02ee08b449691c880e7278c03988b310da08b404d8e8f016a2a92039c073003501a600d88dd00d201ce2b58a1080d301a406389dd0842216c35e8dd9102e1de44f18663007606ac4e4406982ee08b400d88dd13c601a42b589f50d962812034c177045a278c034885500e6198483f89e880e72ed44f1406993c61af440b87791b8e27ea022c75f0115006e03480450036004c40b877900e62a744b580ad020101ce022801b00e6025c37e8255154a0052039c07313c6006c00988170ef201a43ed83231b9608b44fa8083a2ba4612039c04501a101a600d83110d6a01cc041808708524a0c30d80970d6642249ac80690a2e35b434a408780e6020c04e801b0026206434e8177017e21ec4eb89d91e8a1a1c04f8087145d02fe0bb822d0036004c40b8779064602b609c8920813b011400d801310321a744b5809d12ca201c12a808a813b011437e896a810701144b7801b013a05dc7ef809f010502767ef80ab0076020e4f1801b0026) (ReplayFast.packedGroup 6 0x1b847ef81470292001403b841d0f4101de01c828b0cb21974277882680df1ea41e04035837a0142012c1bd0145001e1c2800506221a7c366807705e2304c3f6838f06f20ddc0bc82771de211fc32b866711b1001607c8004800306f41c286d90002036c0038025087e4082012c3850db2001c075919f07a60de426d86990d2e1d4c7198656800f03ac06d919f037a0e1424684eb09da40841e9837909b64262000d19f037a021c1c28121000a3f7c03781d10c66009461c800701ae02a44138401006a0de41be83c30caa267c061808d190e00043158c82806b0e140de8fdf010e01bc0e88633004a30e400380050152209c20080d7022e073c8cf880d2131001e1c28121000e02dc0728319024d00961c281bd1fbe021c0378633039e07440028035022e035c1d18c9b016e02e418c8024806b021c1c28fdf00de073c3198121006a16a432e836f0d3600f6357882e806b0e147ef808700de07440e78633006a040c06b812106f20f8c18c90d7018220ba01ac1bd1fbe02dc07283190656009641780af02a1001607880050132034c06e80df01c2009401a88770a1500161c280f10db2001443b803d02420104045869901e60de41be803905be24d2045c38501e2010409081bd0116043c2f785f7021a07440e7863324f602dc1e88039244e047c1df8b77019100f60788101007900161c280f10db2021c002810b006a13d432b4087870a0a249a1837a800b03c402083850242021c0e881cf0c660f44195803906fa001408f878f03ee032407f86830a9208ec5bb40878dc201be0fc80d4808303d4083810e807b039c045403581f203c4088400ba45e0e1c6f7800b00a600f402081051fbe17a409d80350269010601e861708c2186a01ec053001637bc1c3922f007a047430d89690cad00f6098800b1bde48bc36f808700de00f40204087801607f481280b301d101060378041009101be00586df0c12021c074404180160102029c0e92049010691783871bde047436f80fb07ce3e9405d83e906760cc434d403d870e0c9407d806f1f4a0fa2005c50301b637bc1c3922f02121b7c2d98d390ea6014c00580fb0c360eac1e28fcd084e3b9c30288af07b63a7c0aa8001187630dc6198b67184230c4020825f01ee00f416780a680a713b42df400b8ea6172428180db1bde0e1c91780fb0b6644ac017822d018604247328053022a18548c0800b080e448a029c277013a37bc1c381090dbe08b439a8053064642c43bb878107d21e2c1c78e831982010a043c0b3006b07f406b80dd245e0e1c6f7811d0dbe34e407d86570b1e209c01a843b12121cd41f483a703e6021c2af40b3a45e0e1c6f7811d0dbe3f7c80e80fd05f203bc10280b301760cec6b740fd9bde1b7c7ef8657203a0be441380ef207e081405980fd0175047641480fa822b49cc6f78387245e042436f85b31a72185c427813101f603a47d2811d1052195407584f5022a053c6228c4b0b16304208ec6df1a7203a430a85b31bde48bc084865707fa209c06d814f0e8a2dac02e411b8cc6014201dc03b063d04663be82a0821342fc43b8109012100ce086814b12aa043c0ac803325d5045e2c485dc822b16240cf408b8b46022a088c5a50115043e2d3808a821b1244045410b892a022a083c497011504062e8808a81f3065404540f58a4a022a079c527011503c62d8808a81db16b404540e98b56022a073c51f01150236171808c81cb0e0408540e39fbe041a059c0db016502be28d841881573f7c0554073815e1984063807281b313e4039403b86120c1c01d40038006054a068c00301c5032e001875c801b000c00640c98006256a062c003022d002e001800a8083000c020406180060182061c003167502fe0018354815f000c37440ad80061b8a051c0031581027600185c28137000c30e40938006344a048c00305650216001892680ff000c569407d80062c5a039c003151901c60018b1c80db000c4b6406b800626ba034c003137d0196001897480c7000c540405f8006287202ec0031445016e0018a4c80ab000c529405180062962027c003162101360018b208097000c57c404980062b2a023c0031655010e0018adc807f000c51d403b80062aa201bc00315cd00be0018aa08057000c51a402980062672011c00313f1008600189c4803b000c516401b8006273a00ac00313c1004e0018a008023000c4f74005969e022a001c0130022000c0638177045a0014042801b0c9603cc40b8779016a3c0a009c0150026205c0088003018e001400e8a8f0cc2048a00ec0150026205c3bc80030022031c0bb822d000a01cc2b7814c802b00440018085018e05dc15686b5008602148f1801b1fea205c3bc8011002a000c43b80c702ee08b4002801d02b6198401088f1001e15ac2874021810a2a7a00ec2411556371c5334015803a006c00a8649010a004400180c702ee0ab435a835900020904079881d0ec2047415582a323c608b414781a505e609d45f3881b0ade46e4533401d8022021400180c702ee0ab435a83590002006c00a82411561005600880850006031c0bb82ad0d6a0d64000811d05560a8c00283af00362b240248cbf17da099466c861308de11746688cd5075a334a008c00300220214010801d01e6205c3f4877900760014201808b0b7a13fc23f822d071200548f1801b0046)) (q (ReplayFast.packedGroup 5 0x4403f4019845e01b2009c10d008a19744aa80130b7d003608686570cba0b840a5861b003213247d1800103e9002e7ef811b00160034012802f018e02ac0258047073a0082012d1310055002e012800b0bbe198416140258cc2013408d8fdf22620034012802b8296043432b865d0056010401c80f3025a056434d84f50079009608d80ab0096011c08d802f018e1444010808f022500766e3801706450036095800c802708a400e400b8016046c33080c70099002e017803f00660e1c7ef800b015633ec01a8b26801700fc0198fdf0cc201f4012806b00a60e7400580430d5e004c05082311e0e090c01887770d320c14116862f08fe355c0448eb10ad24cb2019c663006500fe33180490067028c02d802f00ca004401f839d01ce00ca024c02f1fbe006c02b8047009200d6034800f006a0e740a540578cc20132024c0470b6a0124010400d8f7a08d4141800c8093006c7ef80350095010620d85d51c0900d6898928d073a1ddc086878b0cba09dc1418efb02f200ae020810f01e600e2013c68f02320c72012c66100e10076073917c803702ac05e801b000a011a00dc1bd0a52006c01080e3060a1a5c1a6802f06b2235200dc66101560132008c001002100660a5810d098500460288011005e0014056805d0122025200ad15f1189004600a802f0d42006433186f51a9e00447f980488033006c00a8011005e02540284015805e0054061805100ba09c402440158d9a039c357869b062e2382008c0050121003615d84b90cb900161938bbf0af6006428b88111eae030c5df8133016a3a3c00c88dd269e4a7407686cd000a1a8401283231fe600ac1178010800b028c0028015003a0344006864705de3d3c0668b40804b1b347ab80b51d1e028c6964019803210b481a8bbe8033025c7ef802707a9005e0148143006d004e04f918b0461001e59380b100f9001606c8a9c8003017401a8001009206f408d80050d9a00640174001806a198c00080470d3e00143668311070a001c1bc838f006a06f48cf837d04ee004c04d8d0a80271b34331880f0ede01d2003c31124d206f4052809b02f2001400080470d3e1b3401a800700c6004c331801722d6190c03c4007837a3f7c01280a5013605e40028001008e00d402b800700e5015e34f86cd22d6342c23f838f019e02e2012c19102f2001400080470d3e1b347ef803500ee009402b8643101e45ac37d847f0cae199c67c847f0cba09dc00286cd0002011c34f80a5004a203c3b7803500eb018c1db801280033a3c0de808710ee16ec000800503223f7c2dd851700ea1d4403b4087810e061437e86e0810f06143708483030a) (ReplayFast.packedGroup 4 0x48005005e003c0058007002e0004001400b800e0244350800b001a1b443c08011063e0c14071400d80260144023868d000e0244006813080270a3c00780070d42002c0098017013a0312009c28f002100060008013002a1b7c36680e91a71005600a800100261b7c08486a100161b443c0803b00ce357c18280a0802b0004084800f000e002c0528029006e016404e8014801f001c005809122d9001e0078013037a006c0078013037a0274000922f018e00ac003400f8002004c91781bd0007002c8b6800f0006027403d856d0191004e008801900020424009801b805600da009c01b013a002c04088e300b6015411680b10c2e186c05f80cb080e46d4009401b813a1a84005805f0046238c116802d226a02fa00cc09d0d42002c062400d865a403c1168407224100060068019005e0004042800b22da009200cc02f00020034042800b22da007a006c001005e1a840058019001a006c04e86d10f020072006c019008e00bc000800b0042014402c858d05e2101c3668027001a013200cc00b000200bc023822d0062186c203805900320182018c001004200bc350800b003602743688781008e050c41687df0105007e00d807e8003002c023801f00a20004025802f0102017200fc0930036013c04e806f003d00ae09f80c8804b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30178 : (runProg 6 (evenMask 217) (s30178,get4 s30178 0) p30178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h56 h63 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z5125 u84 84),Z799,Z799⟩,⟨(R u65 Z1698 65),Z7022,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2500⟩,⟨⟨(R Z164 u36 36),(R Z4148 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u117 Z1053 117),(R Z5350 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1873,(R (R Z7444 u16 16) u28 28),Z1873,Z1873⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4670 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5610,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2058,Z3351⟩,⟨⟨Z606,(R Z4950 u90 90),Z606,Z606⟩,⟨(R u126 Z1530 126),Z6802,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u107 Z2274 107),Z3570⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 (R u100 Z1750 100) 114),(R Z7085 u28 28),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,Z2619⟩,⟨⟨Z269,(R Z4258 u90 90),Z269,Z269⟩,⟨(R Z1102 u30 30),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1930,(R Z7529 u28 28),Z1930,Z1930⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R (R Z5752 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 (R u107 Z2123 107) 121),Z3388⟩,⟨⟨Z650,Z4980,Z650,Z650⟩,⟨Z1581,Z6884,Z1581,Z1581⟩,(R Z2342 u125 125),Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5246 u63 63) u127 127),Z926,Z926⟩,⟨(R u107 (R u100 Z1796 100) 107),Z7158,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R Z2663 u113 113)⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5481,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R Z7689 u28 28),Z1968,Z1968⟩,Z3115⟩,⟨⟨Z458,(R (R (R Z4837 u63 63) u76 76) u127 127),Z458,Z458⟩,⟨Z1379,Z6049,Z1379,Z1379⟩,(R Z2187 u122 122),Z3445⟩,⟨⟨Z690,(R (R Z5041 u63 63) u127 127),Z690,Z690⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6900,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2401,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R Z5317 u90 90),Z974,Z974⟩,⟨(R u100 Z1856 100),(R Z7322 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z4420 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5543,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),(R Z7753 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z517 u43 43),(R Z4906 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6734,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u107 Z2238 107),Z3512⟩,⟨⟨(R u7 Z723 7),(R (R Z5086 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z6966,Z1652,Z1652⟩,Z2459,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R Z5146 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1717,(R Z7043 u28 28),Z1717,Z1717⟩,Z2504⟩,⟨⟨Z194,(R Z4172 u84 84),Z194,Z194⟩,⟨(R u117 Z1064 117),(R Z5366 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),(R Z7457 u16 16),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4730 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5630,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2071,Z3357⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨(R u126 Z1542 126),Z6814,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2295,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5198 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1755 114),(R Z7108 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2630⟩,⟨⟨Z288,(R Z4271 u90 90),Z288,Z288⟩,⟨Z1107,Z5429,Z1107,Z1107⟩,⟨Z1940,Z7586,Z1940,Z1940⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4785 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1360,(R (R Z5782 u63 63) u127 127),Z1360,Z1360⟩,Z2136,Z3415⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4989,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,(R Z2347 u125 125),Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z5270,Z941,Z941⟩,⟨(R u107 Z1808 107),Z7167,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2675⟩,⟨⟨(R u7 Z309 7),(R (R Z4366 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u118 118),(R Z7695 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z3120 u122 122)⟩,⟨⟨Z484,(R (R (R Z4858 u63 63) u76 76) u127 127),Z484,Z484⟩,⟨Z1386,(R Z6363 u28 28),Z1386,Z1386⟩,(R u107 Z2221 107),Z3451⟩,⟨⟨Z696,(R Z5059 u84 84),Z696,Z696⟩,⟨Z1637,Z6925,Z1637,Z1637⟩,(R (R Z2424 u43 43) u63 63),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5327 u90 90),Z982,Z982⟩,⟨(R u100 Z1860 100),Z7349,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z330 71),Z4515,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5550 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2013 71),Z7844,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3320⟩,⟨⟨(R u107 Z538 107),(R Z4913 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1470 u30 30),Z6744,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2242,Z3522⟩,⟨⟨(R u71 Z739 71),(R Z5091 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z6986,Z1656,Z1656⟩,Z2482,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1738 u36 36) u50 50),Z7066,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4195,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5375 u90 90),Z1077,Z1077⟩,⟨(R u117 Z1905 117),(R Z7491 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),(R Z4737 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨Z631,(R (R Z4965 u63 63) u127 127),Z631,Z631⟩,⟨Z1554,Z6837,Z1554,Z1554⟩,(R Z2319 u46 46),Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,Z5208,Z885,Z885⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7128 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2646⟩,⟨⟨Z293,(R Z4283 u90 90),Z293,Z293⟩,⟨Z1116,(R (R Z5442 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1951,(R Z7591 u28 28),Z1951,Z1951⟩,(R u121 Z3059 121)⟩,⟨⟨Z436,(R (R (R Z4812 u63 63) u76 76) u127 127),Z436,Z436⟩,⟨Z1368,(R (R Z5822 u63 63) u127 127),Z1368,Z1368⟩,(R Z2161 u46 46),Z3425⟩,⟨⟨Z680,(R (R Z5011 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1602 u127 127),Z6892,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u126 Z2384 126),Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4020 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5291 u63 63) u127 127),Z958,Z958⟩,⟨(R u100 Z1848 100),(R Z7198 u16 16),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u100 Z2700 100)⟩,⟨⟨(R u7 Z317 7),Z4382,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5514,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),(R Z7733 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1391,(R Z6495 u28 28),Z1391,Z1391⟩,(R u107 Z2228 107),Z3458⟩,⟨⟨Z702,(R (R (R Z5072 u63 63) u84 84) u127 127),Z702,Z702⟩,⟨Z1641,Z6931,Z1641,Z1641⟩,Z2429,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z5333 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z1864 100),Z7388,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R u56 Z1197 56),Z5567,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u71 Z2021 71),Z3324⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨Z1485,(R Z6779 u16 16),Z1485,Z1485⟩,Z2261,Z3533⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z6994 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2487,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z7078 u16 16),Z1743,Z1743⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,Z7518,Z1919,Z1919⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2115 121),Z3382⟩,⟨⟨Z644,Z4971,Z644,Z644⟩,⟨(R Z1577 u63 63),(R Z6846 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2330,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3971 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5228,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z7133 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2659⟩,⟨⟨Z297,(R (R (R Z4311 u63 63) u90 90) u127 127),Z297,Z297⟩,⟨(R Z1126 u118 118),(R (R Z5463 u63 63) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,(R Z7595 u28 28),Z1957,Z1957⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z452,(R Z4824 u76 76),Z452,Z452⟩,⟨Z1373,(R (R Z5852 u63 63) u127 127),Z1373,Z1373⟩,Z2177,Z3433⟩,⟨⟨Z684,(R (R Z5020 u63 63) u127 127),Z684,Z684⟩,⟨Z1606,Z6896,Z1606,Z1606⟩,(R u126 Z2391 126),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z5312 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1852 100),(R Z7293 u16 16),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4414,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5535,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z7739 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z496,(R (R (R Z4897 u63 63) u76 76) u127 127),Z496,Z496⟩,⟨(R (R Z1442 u84 84) u90 90),Z6723,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2234 107),Z3501⟩,⟨⟨(R u7 Z716 7),(R (R Z5077 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R Z6942 u16 16),Z1646,Z1646⟩,(R u107 Z2438 107),Z3707⟩⟩,⟨⟨⟨Z155,(R (R Z4127 u84 84) u90 90),Z155,Z155⟩,⟨Z1044,(R Z5342 u90 90),Z1044,Z1044⟩,⟨(R u100 Z1868 100),(R Z7400 u16 16),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u56 Z2890 56)⟩,⟨⟨(R u7 Z340 7),Z4642,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z5586 u63 63) u127 127),Z1222,Z1222⟩,(R u56 Z2044 56),Z3333⟩,⟨⟨Z599,(R Z4939 u90 90),Z599,Z599⟩,⟨(R Z1496 u125 125),(R Z6789 u16 16),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u107 Z2269 107),Z3564⟩,⟨⟨Z787,(R Z5113 u84 84),Z787,Z787⟩,⟨(R u1 Z1674 1),Z7005,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2493,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R (R (R Z5126 u63 63) u84 84) u127 127),Z800,Z800⟩,⟨(R u65 Z1703 65),Z7023,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2501⟩,⟨⟨(R Z165 u36 36),(R Z4151 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u117 Z1056 117),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1876,(R (R Z7446 u16 16) u28 28),Z1876,Z1876⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4671 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5615,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u100 Z2061 100),Z3352⟩,⟨⟨Z609,(R (R (R Z4951 u63 63) u90 90) u127 127),Z609,Z609⟩,⟨(R u126 Z1535 126),Z6804,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u107 (R u100 Z2276 100) 107),Z3572⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z7096,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,Z2620⟩,⟨⟨Z270,(R Z4259 u90 90),Z270,Z270⟩,⟨Z1103,Z5420,Z1103,Z1103⟩,⟨Z1931,(R Z7568 u28 28),Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u65 Z421 65),(R Z4774 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5767 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 (R u107 Z2125 107) 121),Z3390⟩,⟨⟨Z651,Z4981,Z651,Z651⟩,⟨Z1582,Z6885,Z1582,Z1582⟩,(R Z2344 u125 125),Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z5258,Z935,Z935⟩,⟨(R u107 (R u100 Z1799 100) 107),Z7159,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,Z2666⟩,⟨⟨(R u7 Z305 7),Z4331,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u118 118),(R Z7690 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3116⟩,⟨⟨Z459,(R Z4849 u76 76),Z459,Z459⟩,⟨Z1381,(R Z6063 u28 28),Z1381,Z1381⟩,(R Z2188 u122 122),Z3446⟩,⟨⟨Z691,(R (R Z5050 u63 63) u127 127),Z691,Z691⟩,⟨Z1633,Z6919,Z1633,Z1633⟩,Z2403,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5322 u90 90),Z976,Z976⟩,⟨(R u100 Z1857 100),Z7338,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4466 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5544,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),(R Z7754 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3317⟩,⟨⟨(R Z518 u43 43),(R Z4907 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1447,Z6735,Z1447,Z1447⟩,(R u107 Z2239 107),Z3517⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,Z6967,Z1653,Z1653⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z807 u76 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1734 u36 36),Z7049,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2505⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5368 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1899,(R Z7470 u16 16),Z1899,Z1899⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4731 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R (R Z5631 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u100 Z2074 100),Z3359⟩,⟨⟨Z625,Z4956,Z625,Z625⟩,⟨(R u126 Z1546 126),Z6816,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2310,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z859 u113 113),(R Z5203 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1757 114),(R Z7118 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2632⟩,⟨⟨Z289,(R Z4274 u90 90),Z289,Z289⟩,⟨Z1108,(R (R Z5430 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R Z7588 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4792 u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R Z5788 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2151,Z3420⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4990 u63 63) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,(R u126 Z2377 126),Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,Z5272,Z942,Z942⟩,⟨(R u100 Z1845 100),Z7170,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u56 Z2684 56)⟩,⟨⟨(R u7 Z314 7),(R (R Z4367 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u118 118),Z7723,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3121 u122 122)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4863 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1388,Z6383,Z1388,Z1388⟩,(R u107 Z2222 107),Z3452⟩,⟨⟨Z699,(R Z5062 u84 84),Z699,Z699⟩,⟨Z1638,Z6926,Z1638,Z1638⟩,(R (R Z2426 u43 43) u63 63),Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z5329 u90 90),Z983,Z983⟩,⟨(R u100 Z1861 100),(R Z7357 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1183,Z5559,Z1183,Z1183⟩,⟨(R u71 Z2016 71),Z7845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3321⟩,⟨⟨(R Z540 u76 76),(R Z4914 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1472 u30 30),Z6746,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2254,Z3524⟩,⟨⟨(R u71 Z740 71),(R Z5092 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,Z6987,Z1657,Z1657⟩,Z2484,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5165 u84 84),Z811,Z811⟩,⟨(R u100 Z1739 100),(R Z7068 u16 16),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u114 Z2602 114)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5377 u90 90),Z1079,Z1079⟩,⟨(R u117 Z1909 117),Z7497,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2948 57)⟩,⟨⟨Z386,(R Z4741 u76 76),Z386,Z386⟩,⟨(R u121 Z1276 121),Z5709,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2100 57),Z3376⟩,⟨⟨Z632,Z4966,Z632,Z632⟩,⟨Z1556,(R Z6839 u28 28),Z1556,Z1556⟩,(R Z2320 u46 46),Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u50 50),Z5211,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1788 u36 36),(R Z7130 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2649⟩,⟨⟨Z294,(R Z4306 u90 90),Z294,Z294⟩,⟨Z1119,Z5454,Z1119,Z1119⟩,⟨Z1952,(R Z7592 u28 28),Z1952,Z1952⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z440,(R Z4813 u76 76),Z440,Z440⟩,⟨Z1369,(R (R Z5831 u63 63) u127 127),Z1369,Z1369⟩,(R Z2162 u46 46),Z3427⟩,⟨⟨Z681,Z5014,Z681,Z681⟩,⟨(R Z1603 u127 127),Z6893,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u126 Z2386 126),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4030 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z5296,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1849 100),(R Z7217 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u114 (R u100 Z2706 100) 114)⟩,⟨⟨(R u71 Z318 71),Z4383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5519,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),(R Z7734 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z491 u90 90),(R Z4884 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R Z6551 u28 28),Z1392,Z1392⟩,(R u107 Z2230 107),Z3489⟩,⟨⟨Z703,(R (R Z5073 u84 84) u90 90),Z703,Z703⟩,⟨Z1642,(R Z6932 u16 16),Z1642,Z1642⟩,Z2431,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4118 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u28 28),(R Z5335 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u100 Z1865 100),Z7390,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z335 7),(R (R Z4586 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1200 56),Z5570,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u71 Z2022 71),Z3326⟩,⟨⟨Z561,Z4929,Z561,Z561⟩,⟨Z1487,(R Z6780 u16 16),Z1487,Z1487⟩,(R (R Z2264 u36 36) u43 43),Z3546⟩,⟨⟨(R u71 Z748 71),(R Z5104 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6995 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2488,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z5173 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1744 114),(R Z7080 u16 16),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z247,(R (R Z4251 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1098 u30 30),(R Z5398 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z7520,Z1924,Z1924⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R (R Z5731 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2117 121),Z3384⟩,⟨⟨Z646,Z4972,Z646,Z646⟩,⟨(R Z1578 u63 63),Z6857,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2332,Z3610⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),Z35,Z35⟩,⟨Z917,Z5233,Z917,Z917⟩,⟨(R u100 Z1792 100),(R Z7134 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2660 u113 113)⟩,⟨⟨Z298,(R (R (R Z4312 u63 63) u90 90) u127 127),Z298,Z298⟩,⟨(R Z1127 u118 118),Z5466,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1959,(R Z7596 u28 28),Z1959,Z1959⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z453,(R (R (R Z4825 u63 63) u76 76) u127 127),Z453,Z453⟩,⟨Z1374,(R (R Z5868 u63 63) u127 127),Z1374,Z1374⟩,(R Z2183 u122 122),Z3437⟩,⟨⟨Z686,(R (R Z5035 u63 63) u127 127),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6897,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2393 126),Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5313 u90 90),Z969,Z969⟩,⟨(R u100 Z1853 100),(R (R Z7297 u16 16) u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z4417 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z7742 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z499,(R (R (R Z4903 u63 63) u76 76) u127 127),Z499,Z499⟩,⟨(R (R Z1443 u76 76) u90 90),Z6725,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u107 Z2235 107),Z3503⟩,⟨⟨(R u7 Z719 7),(R (R Z5078 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z6949 u28 28),Z1649,Z1649⟩,(R u107 Z2440 107),Z3708⟩⟩,⟨⟨⟨Z158,(R (R Z4128 u84 84) u90 90),Z158,Z158⟩,⟨(R Z1046 u53 53),(R Z5344 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1869 100),(R Z7412 u16 16),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u56 Z2891 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z4645 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),Z5598,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2045,Z3335⟩,⟨⟨Z602,(R Z4941 u90 90),Z602,Z602⟩,⟨(R Z1497 u125 125),Z6793,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u107 (R u100 Z2270 100) 107),Z3566⟩,⟨⟨Z788,(R (R (R Z5114 u63 63) u84 84) u127 127),Z788,Z788⟩,⟨(R u65 Z1689 65),Z7010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2495,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,(R Z5138 u84 84),Z804,Z804⟩,⟨(R Z1706 u113 113),Z7025,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2502⟩,⟨⟨(R Z166 u36 36),(R Z4159 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u117 Z1058 117),(R Z5363 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R (R Z7449 u16 16) u28 28),Z1893,Z1893⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4706 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5616 u63 63) u127 127),Z1235,Z1235⟩,(R u100 Z2067 100),Z3353⟩,⟨⟨Z615,Z4952,Z615,Z615⟩,⟨(R u126 Z1536 126),Z6807,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u100 Z2279 100),Z3574⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5193 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R Z7097 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2623⟩,⟨⟨Z284,(R Z4263 u90 90),Z284,Z284⟩,⟨Z1104,Z5421,Z1104,Z1104⟩,⟨Z1934,(R Z7578 u28 28),Z1934,Z1934⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),(R Z4777 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5769,Z1341,Z1341⟩,(R u121 Z2126 121),Z3412⟩,⟨⟨Z652,Z4983,Z652,Z652⟩,⟨Z1584,(R Z6886 u16 16),Z1584,Z1584⟩,(R Z2345 u125 125),Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5266,Z938,Z938⟩,⟨(R u107 Z1802 107),Z7161,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u56 Z2671 56)⟩,⟨⟨(R u7 Z306 7),Z4338,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5489,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R Z7692 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3117⟩,⟨⟨Z462,(R Z4852 u76 76),Z462,Z462⟩,⟨Z1384,(R Z6111 u16 16),Z1384,Z1384⟩,(R u107 Z2219 107),Z3447⟩,⟨⟨Z692,(R (R Z5056 u63 63) u127 127),Z692,Z692⟩,⟨Z1634,Z6920,Z1634,Z1634⟩,(R (R Z2422 u43 43) u63 63),Z3665⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,⟨Z977,(R Z5325 u90 90),Z977,Z977⟩,⟨(R u100 Z1858 100),(R Z7343 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4467 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5546,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),(R Z7759 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318⟩,⟨⟨(R Z519 u43 43),(R Z4910 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,Z6737,Z1461,Z1461⟩,(R u107 Z2240 107),Z3519⟩,⟨⟨(R u71 Z733 71),(R Z5088 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,Z6976,Z1654,Z1654⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R Z5152 u84 84),Z808,Z808⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7058 u28 28),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2506⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5371 u90 90),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R Z7475 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4733 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R (R Z5637 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2080 u120 120),Z3372⟩,⟨⟨Z628,Z4959,Z628,Z628⟩,⟨(R Z1547 u90 90),(R Z6829 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2316 u46 46),Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5206 u90 90),Z864,Z864⟩,⟨(R u114 Z1758 114),Z7124,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2644⟩,⟨⟨Z290,(R Z4275 u90 90),Z290,Z290⟩,⟨Z1113,Z5433,Z1113,Z1113⟩,⟨(R Z1948 u46 46),(R Z7589 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4797 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5818,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2157 u46 46),Z3422⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5002,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,Z6890,Z1600,Z1600⟩,(R u126 Z2380 126),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨(R u100 Z1846 100),Z7184,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5510,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z7728,Z1977,Z1977⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z488 u76 76),(R Z4866 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,(R Z6411 u28 28),Z1389,Z1389⟩,(R u107 Z2224 107),Z3454⟩,⟨⟨Z700,(R Z5063 u84 84),Z700,Z700⟩,⟨Z1639,Z6927,Z1639,Z1639⟩,(R (R Z2427 u43 43) u63 63),Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z5330 u90 90),Z986,Z986⟩,⟨(R u100 Z1862 100),Z7366,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z332 71),Z4546,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,Z5564,Z1193,Z1193⟩,⟨(R u71 Z2018 71),Z7851,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨Z548,(R Z4919 u84 84),Z548,Z548⟩,⟨Z1476,(R Z6749 u16 16),Z1476,Z1476⟩,Z2255,Z3528⟩,⟨⟨(R u71 Z742 71),(R Z5097 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R Z6992 u28 28),Z1658,Z1658⟩,Z2485,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5167 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R Z7069 u16 16),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5380 u90 90),Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z7499,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R Z4744 u76 76),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5710,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2102 57),Z3378⟩,⟨⟨Z635,Z4968,Z635,Z635⟩,⟨Z1564,(R Z6841 u28 28),Z1564,Z1564⟩,Z2323,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),Z5220,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z7131 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2656⟩,⟨⟨Z295,(R (R (R Z4309 u63 63) u90 90) u127 127),Z295,Z295⟩,⟨(R Z1124 u118 118),Z5456,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,(R Z7593 u28 28),Z1954,Z1954⟩,Z3071⟩,⟨⟨Z444,(R Z4816 u76 76),Z444,Z444⟩,⟨Z1370,(R (R Z5837 u63 63) u127 127),Z1370,Z1370⟩,Z2171,Z3428⟩,⟨⟨Z682,Z5016,Z682,Z682⟩,⟨(R Z1604 u127 127),Z6894,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u126 Z2388 126),Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z5297 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1850 100),(R Z7238 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z319 71),Z4384,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),(R Z7736 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4887 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1393,Z6713,Z1393,Z1393⟩,(R u107 Z2232 107),Z3491⟩,⟨⟨Z704,(R (R Z5074 u84 84) u90 90),Z704,Z704⟩,⟨Z1643,(R (R Z6936 u16 16) u28 28),Z1643,Z1643⟩,(R u107 Z2432 107),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u28 28),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u100 Z1866 100),Z7391,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z4587 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5571 u63 63) u127 127),Z1203,Z1203⟩,(R u71 Z2023 71),Z3327⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4935,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1490,(R Z6782 u16 16),Z1490,Z1490⟩,(R (R Z2266 u36 36) u43 43),Z3547⟩,⟨⟨(R u71 Z749 71),(R Z5105 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),(R Z6996 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2489,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z5176 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 Z1746 114),Z7082,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨Z267,(R Z4254 u90 90),Z267,Z267⟩,⟨(R Z1100 u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1925,(R Z7522 u28 28),Z1925,Z1925⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z405 1),(R (R Z4754 u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5736,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2119 121),Z3385⟩,⟨⟨Z647,Z4977,Z647,Z647⟩,⟨(R Z1579 u63 63),Z6858,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2336,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R (R Z5234 u63 63) u127 127),Z919,Z919⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z7136 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R Z2661 u113 113)⟩,⟨⟨(R u7 Z302 7),Z4315,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),Z5468,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,(R Z7633 u28 28),Z1963,Z1963⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z455,(R Z4828 u76 76),Z455,Z455⟩,⟨Z1375,(R Z5991 u28 28),Z1375,Z1375⟩,(R Z2185 u122 122),Z3441⟩,⟨⟨Z687,Z5037,Z687,Z687⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6898,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z2394 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5314 u90 90),Z971,Z971⟩,⟨(R u100 Z1854 100),(R Z7301 u16 16),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z324 71),(R (R Z4418 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R Z7743 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z514,(R Z4904 u84 84),Z514,Z514⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6726,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u107 Z2236 107),Z3505⟩,⟨⟨(R u7 Z720 7),(R (R Z5080 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z6961 u28 28),Z1650,Z1650⟩,(R Z2451 u127 127),Z3710⟩⟩,⟨⟨⟨Z162,(R Z4131 u84 84),Z162,Z162⟩,⟨(R Z1047 u53 53),(R Z5345 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1870 100),(R (R Z7413 u16 16) u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u56 Z2894 56)⟩,⟨⟨(R u7 Z344 7),(R (R Z4646 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5607 u63 63) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2052 u36 36),Z3337⟩,⟨⟨Z603,(R Z4942 u90 90),Z603,Z603⟩,⟨(R Z1498 u125 125),Z6795,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u107 Z2271 107),Z3568⟩,⟨⟨Z794,(R Z5117 u84 84),Z794,Z794⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2498,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R Z5141 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1712,(R Z7038 u16 16),Z1712,Z1712⟩,Z2503⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4163 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1060,(R Z5365 u90 90),Z1060,Z1060⟩,⟨(R Z1894 u53 53),(R (R Z7452 u16 16) u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4707 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5625,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2069 100),Z3355⟩,⟨⟨Z620,Z4953,Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z6808 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u100 Z2285 100),Z3575⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z7105,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2629⟩,⟨⟨Z287,(R Z4270 u90 90),Z287,Z287⟩,⟨Z1105,Z5424,Z1105,Z1105⟩,⟨Z1937,Z7584,Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5773 u63 63) u127 127),Z1358,Z1358⟩,(R u121 Z2128 121),Z3413⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨Z1585,Z6887,Z1585,Z1585⟩,(R Z2346 u125 125),Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5267 u63 63) u127 127),Z940,Z940⟩,⟨(R u107 Z1805 107),Z7163,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 Z2673 56)⟩,⟨⟨(R u7 Z308 7),Z4362,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u118 118),(R Z7693 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3118 u122 122)⟩,⟨⟨Z473,(R Z4857 u76 76),Z473,Z473⟩,⟨Z1385,(R Z6131 u28 28),Z1385,Z1385⟩,(R u107 Z2220 107),Z3449⟩,⟨⟨Z693,(R (R Z5057 u84 84) u90 90),Z693,Z693⟩,⟨Z1635,Z6921,Z1635,Z1635⟩,(R Z2423 u43 43),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R (R Z5326 u63 63) u90 90) u127 127),Z980,Z980⟩,⟨(R u100 Z1859 100),Z7348,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2825⟩,⟨⟨(R u71 Z329 71),Z4514,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),(R Z7768 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u107 Z535 107),(R Z4911 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1469 u30 30),(R Z6738 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u107 Z2241 107),Z3521⟩,⟨⟨(R u71 Z736 71),(R Z5089 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z6982 u28 28),Z1655,Z1655⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R Z5155 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1736 u36 36) u50 50),Z7064,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z7490,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4735 u76 76) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R (R Z5646 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2083,Z3373⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨Z1553,Z6835,Z1553,Z1553⟩,(R Z2318 u46 46),Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R (R (R Z5207 u63 63) u90 90) u127 127),Z875,Z875⟩,⟨Z1765,Z7126,Z1765,Z1765⟩,Z2645⟩,⟨⟨Z291,(R Z4282 u90 90),Z291,Z291⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R Z1950 u46 46),(R Z7590 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5821,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2159 u46 46),Z3424⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨(R Z1601 u127 127),(R Z6891 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u126 Z2382 126),Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4018 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z5276 u63 63) u127 127),Z954,Z954⟩,⟨(R u100 Z1847 100),(R (R Z7192 u16 16) u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u114 (R u100 Z2695 100) 114)⟩,⟨⟨(R u7 Z316 7),Z4380,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5511,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z7729,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1390,(R Z6493 u28 28),Z1390,Z1390⟩,(R u107 Z2226 107),Z3456⟩,⟨⟨Z701,(R Z5071 u84 84),Z701,Z701⟩,⟨Z1640,Z6930,Z1640,Z1640⟩,(R u107 Z2428 107),Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5332 u90 90),Z989,Z989⟩,⟨(R u100 Z1863 100),Z7383,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z333 71),(R (R Z4551 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1195 56),(R (R Z5565 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u71 Z2019 71),Z3323⟩,⟨⟨Z550,(R (R (R Z4920 u63 63) u84 84) u127 127),Z550,Z550⟩,⟨Z1484,(R Z6754 u28 28),Z1484,Z1484⟩,Z2258,Z3531⟩,⟨⟨(R u71 Z745 71),(R Z5100 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z6993 u28 28),Z1659,Z1659⟩,Z2486,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5170 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u100 Z1741 100) 114),(R (R Z7072 u16 16) u28 28),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4215,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z7512 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R Z4749 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u107 Z2112 107) 121),Z3380⟩,⟨⟨Z641,Z4969,Z641,Z641⟩,⟨Z1574,(R Z6844 u28 28),Z1574,Z1574⟩,Z2328,Z3606⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z909 114),Z5224,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z7132 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2658⟩,⟨⟨Z296,(R (R (R Z4310 u63 63) u90 90) u127 127),Z296,Z296⟩,⟨(R Z1125 u118 118),Z5457,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,(R Z7594 u28 28),Z1955,Z1955⟩,(R Z3092 u64 64)⟩,⟨⟨Z447,(R Z4819 u76 76),Z447,Z447⟩,⟨Z1372,(R (R Z5846 u63 63) u127 127),Z1372,Z1372⟩,Z2175,Z3430⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R Z1605 u127 127),Z6895,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u126 Z2390 126),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z5306 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1851 100),(R Z7253 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z320 71),Z4391,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5532,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),(R Z7737 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,(R (R (R Z4888 u63 63) u76 76) u127 127),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6721 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u107 Z2233 107),Z3498⟩,⟨⟨Z705,(R (R Z5075 u84 84) u90 90),Z705,Z705⟩,⟨Z1644,(R Z6940 u16 16),Z1644,Z1644⟩,(R u107 Z2434 107),Z3696⟩⟩,⟨⟨⟨Z141,(R (R Z4120 u63 63) u127 127),Z141,Z141⟩,⟨Z1023,(R Z5341 u90 90),Z1023,Z1023⟩,⟨(R u100 Z1867 100),(R Z7398 u16 16),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R Z5580 u63 63) u127 127),Z1210,Z1210⟩,Z2030,Z3328⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4936 u63 63) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1495 u125 125),(R (R Z6783 u16 16) u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2267 u36 36) u43 43),Z3563⟩,⟨⟨(R u71 Z751 71),(R Z5108 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z7000 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2490,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),Z7084,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2613⟩,⟨⟨Z268,(R Z4255 u90 90),Z268,Z268⟩,⟨(R Z1101 u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,(R Z7527 u28 28),Z1928,Z1928⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z4758 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5737 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 (R u107 Z2121 107) 121),Z3386⟩,⟨⟨Z649,(R (R Z4978 u63 63) u127 127),Z649,Z649⟩,⟨Z1580,Z6869,Z1580,Z1580⟩,Z2339,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5245,Z922,Z922⟩,⟨(R u100 Z1794 100),Z7141,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2662 u113 113)⟩,⟨⟨(R u7 Z303 7),Z4327,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,(R (R Z5472 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1965,(R Z7688 u28 28),Z1965,Z1965⟩,Z3114⟩,⟨⟨Z456,(R Z4830 u76 76),Z456,Z456⟩,⟨Z1376,Z6011,Z1376,Z1376⟩,(R Z2186 u122 122),Z3443⟩,⟨⟨Z689,Z5040,Z689,Z689⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6899,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,Z2396,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4058 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5316 u90 90),Z973,Z973⟩,⟨(R u100 Z1855 100),(R Z7303 u16 16),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z4419 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5541 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R Z7752 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z515 u43 43),(R (R Z4905 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6733 u16 16),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u107 Z2237 107),Z3506⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z6965,Z1651,Z1651⟩,Z2454,Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4135 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1049 u53 53),(R Z5347 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1871,(R Z7440 u16 16),Z1871,Z1871⟩,(R u56 Z2897 56)⟩,⟨⟨(R u71 Z361 71),(R (R Z4647 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5609,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u100 Z2057 100),Z3339⟩,⟨⟨Z605,(R Z4945 u90 90),Z605,Z605⟩,⟨(R Z1499 u125 125),(R Z6796 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u107 (R u100 Z2273 100) 107),Z3569⟩,⟨⟨Z798,(R Z5122 u84 84),Z798,Z798⟩,⟨(R u65 Z1694 65),Z7017,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2499,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30178 ok30178)
