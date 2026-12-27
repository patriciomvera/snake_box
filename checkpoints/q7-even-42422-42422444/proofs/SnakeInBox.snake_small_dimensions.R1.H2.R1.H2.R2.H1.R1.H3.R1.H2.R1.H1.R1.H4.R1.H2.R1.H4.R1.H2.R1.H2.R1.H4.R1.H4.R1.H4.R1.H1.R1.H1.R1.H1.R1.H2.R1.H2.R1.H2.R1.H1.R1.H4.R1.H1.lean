import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s40314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451723) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 1053952271081603112) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342661) (lf 9150593986731289870426) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 101165136805910) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887797121270128132100) (lf 1117015860944044039) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 128655344099490) (lf 8634085127377715462188) (lf 128655344099490) (lf 128655344099490)) (node (lf 58829979639883) (lf 134703462678598) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 8781587015776552484896) (lf 15906676909) (lf 15906676909))) (node (node (lf 702645114753925252) (lf 9150503878454858579992) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307581975) (lf 1117021358502264884) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 7674728314962298044424) (lf 5704933395) (lf 5704933395)) (node (lf 2105569) (lf 909831590682116158) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236565) (lf 8265042150715703230492) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 7822338327135587500096) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 882806691430170636) (lf 120410684874907) (lf 120410684874907)) (lf 3260715))) (node (node (node (lf 1597587) (lf 864791188308672523) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 1117012562409111592) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151028807) (lf 1103472077786349576) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 747682206444732442) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155209) (lf 8633778871607937433624) (lf 1155209) (lf 1155209)) (node (lf 130303739125925) (lf 1116992771199516724) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7382630448) (lf 909828290805055524) (lf 7382630448) (lf 7382630448))) (node (node (lf 100065759912082) (lf 9150620972045170425880) (lf 100065759912082) (lf 100065759912082)) (node (lf 855785096552431766) (lf 7822338321638029361206) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48384216547348) (lf 6493920523659648335884) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939732) (lf 9150593952646429409308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 9150611986836148224064) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 7231817312605183361044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 918839882200645643) (lf 13221568645) (lf 13221568645)) (node (lf 12215181474) (lf 1116987273641361452) (lf 12215181474) (lf 12215181474)) (node (lf 40136939708425) (lf 1103478675661520916) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016361) (lf 7453223284083444187168) (lf 8121016361) (lf 8121016361))) (node (node (lf 5570256915) (lf 837753097467363352) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 1116998268757737524) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 7305631303900850290696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 999900283486847014) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929289) (lf 837755296490618908) (lf 88520954929289) (lf 88520954929289)) (node (lf 34088820293674) (lf 8634085132875273601078) (lf 34088820293674) (lf 34088820293674)) (node (lf 14094483606) (lf 7010456379322219577356) (lf 14094483606) (lf 14094483606)) (lf 3178773)) (node (node (lf 53328528793629) (lf 116553870114856) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 9150593976835685220424) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 6494019607249497178132) (lf 53332690018337) (lf 53332690018337)) (lf 3277145))) (node (node (node (lf 9740205152082650513412) (lf 1117004865827602439) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 8633977040986658373676) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 134701315194918) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 909828290536620064) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 29139004497941) (lf 8264979098121896673304) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 1026937269984591924) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 8781397851398063046664) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7453340383171314171946) (lf 2007261) (lf 2007261))) (node (node (lf 50031738724379) (lf 9150404801462079504412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 9150485882748046737466) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 7305649320498383061004) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 12953329817) (lf 981886979388424232) (lf 12953329817) (lf 12953329817)) (node (lf 42336097181701) (lf 9150639015030982262860) (lf 42336097181701) (lf 42336097181701)) (node (lf 1859683) (lf 7453178242589612261398) (lf 1859683) (lf 1859683)) (lf 1116976278524854279)))) (node (node (node (node (lf 548869) (lf 981879282806915083) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1026932871938015272) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 9150639022727563657306) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681061) (lf 6125039693076896153626) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13758603405) (lf 1117018059967332359) (lf 13758603405) (lf 13758603405)) (node (lf 24741897609229) (lf 9150620983040286703660) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 5460866824533992112136) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 7453232293481722200100) (lf 7449960551) (lf 7449960551))) (node (node (lf 954848893111279748) (lf 8486457120597125791768) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 531454995955236886) (lf 7822257256844736544822) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14698586323) (lf 891787498916200456) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 936856486981271620) (lf 17248821441) (lf 17248821441))) (node (node (lf 17594132414484) (lf 8412634117704157593628) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575611) (lf 8265096213702441074752) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 101164465717260) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337))) (node (node (node (lf 872488965) (lf 918834384642424843) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 1103492968507588616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 7453277323980437848090) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1319049) (lf 864774695634141208) (lf 1319049) (lf 1319049)) (node (lf 8707709976289488486564) (lf 954865381221548084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336164282380) (lf 6051207670890045292552) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 909817290588504100) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 819740897712603164) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297241) (lf 8043735279319965663286) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510330671253) (lf 7305577262904345001996) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 936859779073704010) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8265060189303468556360) (lf 106115288670369) (lf 106115288670369)) (node (lf 1576312652513886286) (lf 828750302298767380) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 1026926274868150283) (lf 11074183301) (lf 11074183301)) (node (lf 126456052375714) (lf 8264961094718503436332) (lf 126456052375714) (lf 126456052375714)) (node (lf 5973286983) (lf 134702523662358) (lf 5973286983) (lf 5973286983)) (node (lf 8121000009) (lf 7231871362397781671968) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161191059) (lf 1008889885857579032) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 1008916274136809524) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 8781370829800298774536) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 882796792335859750) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349909) (lf 954848888547082268) (lf 101715631349909) (lf 101715631349909)) (node (lf 105016045559979) (lf 9150611981338590085174) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769429) (lf 7674539165976971395084) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 53330676293661) (lf 126450682724392) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 9150639012831959007304) (lf 13624729795) (lf 13624729795)) (node (lf 53332622901280) (lf 7453277320681902964756) (lf 53332622901280) (lf 53332622901280)) (lf 3244383))) (node (node (node (lf 13490004101) (lf 1035944469373550603) (lf 13490004101) (lf 13490004101)) (node (lf 58827831861283) (lf 9150503889449974857772) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362699792580) (lf 1103492971191943216) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407411962027) (lf 7453340377673756033056) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46731190509573) (lf 9150422813661565763608) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550856883) (lf 1008926169741606964) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 7231916385199915925512) (lf 5436448841) (lf 5436448841)) (node (lf 1810621) (lf 855785096081817648) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897477251082) (lf 8264979100320919928860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 8486457139288823463994) (lf 12953559197) (lf 12953559197)) (node (lf 51683154083914) (lf 828753600296828940) (lf 51683154083914) (lf 51683154083914)) (lf 3195173)) (node (node (lf 1008911880453062808) (lf 900825483422728232) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 828750302432985110) (lf 6913024067) (lf 6913024067)) (lf 94560953106443)))) (node (node (node (node (lf 286739) (lf 1116987273641295883) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1026937269984591912) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 9150621011627589025888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260004) (lf 7305631313796454940698) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112711552835717) (lf 1117019159478976523) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741830492172) (lf 900819985864507444) (lf 24741830492172) (lf 24741830492172)) (node (lf 119860459299010) (lf 6124949611188743929864) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030076833839) (lf 7453250307880231714852) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10256524826167014998022) (lf 9150566928849641881624) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 9150449851752004452406) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 8781559980984648679432) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 936859785516154954) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 8412670146501176623132) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 7674755338759085572108) (lf 14832853197) (lf 14832853197)) (lf 3244351))) (node (node (node (lf 1409392645) (lf 1053942375476805643) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 1117019159478976552) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007083520195) (lf 1103472078054785036) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857387475110) (lf 101165405241370) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1712289) (lf 1026904284635398168) (lf 1712289) (lf 1712289)) (node (lf 8707709976289488437388) (lf 1035930175722176564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 828747002958528520) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 828759099599880230) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 954848888546983964) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 8634031089679745056822) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 2080595991) (lf 954857684640038952) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 8412670170690432434248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1576312652513787934) (lf 7674566191972782178324) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244363))) (node (node (node (lf 73735) (lf 1008916274136809479) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 9150404810258172526636) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 134700912541728) (lf 44535120437257) (lf 44535120437257)) (node (lf 598057) (lf 7453250305681208459296) (lf 598057) (lf 598057))) (node (node (lf 12013756563) (lf 7379517368183718068248) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 981896874993221684) (lf 3288703017) (lf 3288703017)) (node (lf 6375989323) (lf 828752500516749320) (lf 6375989323) (lf 6375989323)) (node (lf 17181909236) (lf 936839987864404006) (lf 17181909236) (lf 17181909236))) (node (node (lf 720660063086346376) (lf 1035913683047710748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 828750301761896460) (lf 66526426865689) (lf 66526426865689)) (lf 3293463)) (node (node (lf 10625756967207516225564) (lf 918834384642424872) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15235375299) (lf 9150539935839179931724) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 999900282278887444) (lf 123710025212065) (lf 123710025212065)) (lf 3285391))) (node (node (node (lf 106507) (lf 1026940568519524363) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 8486457131592242069548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792520) (lf 134702926594110) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071986469458690218) (lf 7674737335355692335136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 83418980732527781374738436) (lf 7822320290746845429784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 1026943867054456884) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 891813890416492552) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248805055) (lf 101166881636400) (lf 17248805055) (lf 17248805055))) (node (node (lf 120409073885339) (lf 7822284264148849655836) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 9150593969139103825978) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 7305676342096147333132) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 3422855203) (lf 1035933474257109032) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342723) (lf 8486529211176512684116) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772459235) (lf 738672808166719510) (lf 15772459235) (lf 15772459235)) (lf 112155286634507)))) (node (node (node (node (lf 1204357) (lf 126450682724363) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1008926169741606952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 828752501724708890) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 6715317487938654404632) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1008906378532012084) (lf 97318390292621) (lf 97318390292621)) (node (lf 128657491845314) (lf 7231754255613330292744) (lf 128657491845314) (lf 128657491845314)) (node (lf 909393) (lf 7453277329477995986980) (lf 909393) (lf 909393))) (node (node (lf 100615582834835) (lf 9150593950447406153752) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7453367415764194721854) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 9150566931048665137180) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738289045536) (lf 8412724209487914467392) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101304989) (lf 6272586620770541846548) (lf 15101304989) (lf 15101304989)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 1026922976333217803) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 981879282806980652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1103492968776024076) (lf 1646665) (lf 1646665)) (node (lf 991335) (lf 909811793030365210) (lf 991335) (lf 991335))) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 981890277923356724) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 6125039683181291503624) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 396334361072549908) (lf 1035913683047612444) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1531963) (lf 8486484158687564480566) (lf 1531963) (lf 1531963)) (node (lf 14161600663) (lf 5903651734897633214476) (lf 14161600663) (lf 14161600663)) (lf 3244303)) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8265123239698251857992) (lf 4765294659) (lf 4765294659)) (node (lf 1843423) (lf 828752501322055700) (lf 1843423) (lf 1843423)) (lf 3244369))) (node (node (node (lf 1122313) (lf 1117002666804314123) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 7527172396562072010796) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1103492970386636836) (lf 5973352521) (lf 5973352521)) (node (lf 60480320979018) (lf 7674638256163890004000) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 15944596496403) (lf 9150404799263056248856) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460909) (lf 1053954470104891444) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 8781388844198808289288) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 792726998811541546) (lf 2105581) (lf 2105581))) (node (node (lf 828750302635262088) (lf 7822239228152575868956) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 855787295844221082) (lf 9150449853951027707962) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426767385) (lf 7453205258689818394636) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 123705863938201) (lf 1035927976698888232) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412128323) (lf 9150593979034708475980) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214564941984) (lf 7453376399873705295892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847))) (node (node (node (lf 1155085) (lf 1117012562409111563) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8634058105779951190060) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 134704134553680) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726117) (lf 909815091565248544) (lf 15906726117) (lf 15906726117))) (node (node (lf 86321931657349) (lf 8633977029991542095896) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140413874196) (lf 1035953265466703924) (lf 29140413874196) (lf 29140413874196)) (node (lf 123159329734856) (lf 1071957875511640072) (lf 123159329734856) (lf 123159329734856)) (node (lf 17181687998) (lf 7453367408067613327408) (lf 17181687998) (lf 17181687998))) (node (node (lf 119859250954395) (lf 8486367050803601473564) (lf 119859250954395) (lf 119859250954395)) (node (lf 35738356211743) (lf 9150639005135377612858) (lf 35738356211743) (lf 35738356211743)) (node (lf 121510733373595) (lf 7231916387398939181068) (lf 121510733373595) (lf 121510733373595)) (lf 3326247)) (node (node (lf 12013838499) (lf 981894675969933352) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 7231916392896497319958) (lf 15504007363) (lf 15504007363)) (lf 125351036780555))))) (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1117002666804314152) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 8486529214475047567450) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7453340372176197894166) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121271134789642) (lf 1117015860944044043) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1103496271471706186) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1071944679627096096) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848893111279762) (lf 8043735262827291246616) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 65425170161703) (lf 7084387493895012302902) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107586627) (lf 882780299661443080) (lf 6107586627) (lf 6107586627)) (node (lf 2105537) (lf 936853188446388286) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236557) (lf 8486403079600620503068) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 8265060184905422045248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867210) (lf 891813890684928012) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309867))) (node (node (node (lf 1597603) (lf 900819985864507399) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 1026943867054456872) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151012419) (lf 1103478674856214536) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526599) (lf 7453250302382673575962) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1319053) (lf 9150287705672744402968) (lf 1319053) (lf 1319053)) (node (lf 103915728511141) (lf 864793387331960884) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 6493920521460625080328) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7453340379872779288612) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 9150638986443679940632) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 8265060179407863906358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 46734747664404) (lf 828743704692031500) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 891820484265033796) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939724) (lf 8486529180390187106332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 9150620994035402981440) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 7453178241490100633620) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 954868679756480519) (lf 10000375941) (lf 10000375941)) (node (lf 15436406946) (lf 7379517379178834346028) (lf 15436406946) (lf 15436406946)) (node (lf 48933703852103) (lf 134702523645972) (lf 48933703852103) (lf 48933703852103)) (node (lf 991333) (lf 7674584212968361459744) (lf 991333) (lf 991333))) (node (node (lf 10134659219) (lf 864774695634239512) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 918844280247222324) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 7453205256490795139080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 1071957877524906022) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349911) (lf 864776894657495068) (lf 101715631349911) (lf 101715631349911)) (node (lf 34088820293658) (lf 9150593966940080570422) (lf 34088820293658) (lf 34088820293658)) (node (lf 14899789974) (lf 7231817308207136849932) (lf 14899789974) (lf 14899789974)) (lf 3195157)) (node (node (lf 53330676293663) (lf 119852807651368) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 8486529204579442917448) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 7453250299084138692628) (lf 53332689952801) (lf 53332689952801)) (lf 3342681))) (node (node (node (lf 79791760605869319544422404) (lf 1117004865827602443) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58826892337187) (lf 9150485875051465343020) (lf 58826892337187) (lf 58826892337187)) (node (lf 110514274869385) (lf 1103492970789290026) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245291) (lf 936849888300892192) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 46731190542357) (lf 8412553050711841521688) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 1035944469373550644) (lf 3557187619) (lf 3557187619)) (node (lf 5436465225) (lf 6494019600652427411464) (lf 5436465225) (lf 5436465225)) (node (lf 2007229) (lf 7453376411968333201450) (lf 2007229) (lf 2007229))) (node (node (lf 50031738740763) (lf 7084387479601361141788) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 9150503897146556252218) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 7453223273088327909388) (lf 52232909905995) (lf 52232909905995)) (lf 3244321)) (node (node (lf 15100813465) (lf 1008908577555300392) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 8265123246295321624660) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 693636811892932630) (lf 6913040483) (lf 6913040483)) (lf 1035913683047514123)))) (node (node (node (node (lf 155659) (lf 1008900880973791243) (lf 155659) (lf 155659)) (node (lf 29140078338083) (lf 1117004865827602472) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289221) (lf 8486529217773582450784) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 828750302701420570) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758734477) (lf 1117018059967332363) (lf 13758734477) (lf 13758734477)) (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 5682227753418909384712) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960527) (lf 8781397866791225835556) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 9150539907251877609496) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 7674755336560062316552) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 909835988728627270) (lf 3162371) (lf 3162371))) (node (node (lf 17594132414476) (lf 9150503880653881835548) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575607) (lf 8412670166292385923136) (lf 12953575607) (lf 12953575607)) (node (lf 999919527894007962) (lf 7453340366678639755276) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 954863182198259719) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 1035953265466703912) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736546106405347334) (lf 1103496267042521096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857387704518) (lf 792718202718519322) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1450121) (lf 900803493189976088) (lf 1450121) (lf 1450121)) (node (lf 8707655931444491223180) (lf 981886979388424244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43985633050636) (lf 828744803935240200) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 8191264186018032074788) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 837755296490520604) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 8265096208204882935862) (lf 136902151184537) (lf 136902151184537)) (node (lf 1098999269653364932) (lf 7453151215494289850380) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195149)) (node (node (lf 2214846487) (lf 94561490010152) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 9150503904843137646664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12913153249393756454942) (lf 7010483405318030360596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1035933474257109003) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 1103472078994309146) (lf 48933166964745) (lf 48933166964745)) (node (lf 8120999977) (lf 7453232291282698944544) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403111059) (lf 1026904284635496472) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 1026930672914726964) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 6125057697579801018376) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7453376409769309945894) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 981870486713958428) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 8634112154473037873206) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332377) (lf 693631314334793740) (lf 53332287332377) (lf 53332287332377)) (lf 3211543)) (node (node (lf 53330676293657) (lf 128649974415400) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 8265096220299510841420) (lf 14161600707) (lf 14161600707)) (node (lf 53332622835744) (lf 909828289731313684) (lf 53332622835744) (lf 53332622835744)) (lf 3277151))) (node (node (node (lf 110511187370117) (lf 1053958868151468043) (lf 110511187370117) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 8043735273822407524396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 1103496269726875696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411765419) (lf 7674728328156437577760) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 7822284261949826400280) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 1026940568519524404) (lf 12282388643) (lf 12282388643)) (node (lf 6510223437) (lf 7453277314084833198088) (lf 6510223437) (lf 6510223437)) (node (lf 1153055660864929980) (lf 882806693846089776) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85232590957989897410068490) (lf 8412553052910864777244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 9150539925943575281722) (lf 12684992669) (lf 12684992669)) (node (lf 51683154083866) (lf 7453232280287582666764) (lf 51683154083866) (lf 51683154083866)) (lf 3227941)) (node (node (lf 1335331) (lf 954868679756480552) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 7453205264187376533526) (lf 7181459523) (lf 7181459523)) (lf 3489988619)))) (node (node (node (node (lf 548883) (lf 100059182432267) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 1035944469373550632) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 9150639026026098540640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 7453205266386399789082) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552966797) (lf 1117021358502264843) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299260428) (lf 918834384642424884) (lf 26391299260428) (lf 26391299260428)) (node (lf 128656552321218) (lf 6272523563778688778248) (lf 128656552321218) (lf 128656552321218)) (node (lf 13503516619794991923246) (lf 765702102512386084) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632912558071889926) (lf 8412724187497681911832) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 7527172402059630149686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 936823495189987336) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 111063023157322) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682651) (lf 8486457122796149047324) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 8486484164185122619456) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 909804096448970764) (lf 14832853149) (lf 14832853149)) (lf 3277119))) (node (node (node (lf 2483134469) (lf 1116992771199516679) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 1117021358502264872) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503794375) (lf 1103478675124649996) (lf 15503794375) (lf 15503794375)) (node (lf 1071983720075411622) (lf 7453340374375221149722) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1712305) (lf 1035911484024356888) (lf 1712305) (lf 1712305)) (node (lf 3288719403) (lf 1116994970222805044) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 7453178234893030866952) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 7453277330577507614758) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233365) (lf 981870486713860124) (lf 48930482233365) (lf 48930482233365)) (node (lf 136351858475160) (lf 9150539923744552026166) (lf 136351858475160) (lf 136351858475160)) (node (lf 1098999269653250196) (lf 8781316788803793485836) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326221)) (node (node (lf 4228112411) (lf 1008900880973791272) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 8486457146985404858440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1576312102422429726) (lf 720657310145576980) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3342667))) (node (node (node (lf 188423) (lf 1008916274136809483) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 9150422824656682041388) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1103478676735262756) (lf 5973286981) (lf 5973286981)) (node (lf 8120770601) (lf 828759099197227040) (lf 8120770601) (lf 8120770601))) (node (node (lf 14161240211) (lf 7822239225953552613400) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 1008918473160097844) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 7453223270889304653832) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461496) (lf 828759099868315690) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278484) (lf 1116978477548339228) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015911211163) (lf 7822284280641524072506) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 7010483400919983849484) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 10625756967207516225560) (lf 954863182198259752) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490641) (lf 7453340371076686266388) (lf 141302345490641) (lf 141302345490641)) (lf 3309935))) (node (node (node (lf 221195) (lf 1035947767908483083) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 8634031084182186917932) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362699776136) (lf 134703329247300) (lf 114362699776136) (lf 114362699776136)) (node (lf 1071986469458493610) (lf 891800693055733792) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657363) (lf 8043681219631762702360) (lf 86321931657363) (lf 86321931657363)) (node (lf 837769598262853778) (lf 1035951066443415604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027432137) (lf 909828288926007304) (lf 14027432137) (lf 14027432137)) (node (lf 16040845503) (lf 1071957878195994672) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073868947) (lf 8043645193033766928412) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 8486529196882861523002) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350171) (lf 7453250294686092181516) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 8634103163766457532500) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 828753600967917590) (lf 15369789635) (lf 15369789635)) (lf 116553870016523)))) (node (node (node (node (lf 1335429) (lf 128649974415371) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1026940568519524392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 9150639029324633423974) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449927751) (lf 7453223280784909303834) (lf 7449927751) (lf 7449927751))) (node (node (lf 647199) (lf 6862891440528599253016) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 1026920777309929524) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 909361) (lf 792723700276658212) (lf 909361) (lf 909361))) (node (node (lf 10268893331) (lf 8486529178191163850776) (lf 10268893331) (lf 10268893331)) (node (lf 855785096552530086) (lf 8486403093894271664182) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972369429) (lf 6051198665889813790732) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326211) (lf 7453376422963449479230) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 8412724189696705167388) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362469408) (lf 8634085138372831739968) (lf 4362469408) (lf 4362469408)) (node (lf 14832804045) (lf 6493947549655459119124) (lf 14832804045) (lf 14832804045)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 1035930175722176523) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 1008900880973856812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 1103496267310956556) (lf 44535120453701) (lf 44535120453701)) (node (lf 843849) (lf 6493992592248802672672) (lf 843849) (lf 843849))) (node (node (lf 1812111379) (lf 8264916047727113371672) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1008911876090232884) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 6493974564656153624584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929301) (lf 1116978477548240924) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115739) (lf 9150566945342316298294) (lf 34638576115739) (lf 34638576115739)) (node (lf 14966907031) (lf 6051225687487578062860) (lf 14966907031) (lf 14966907031)) (lf 3260687)) (node (node (lf 6375858207) (lf 102258474123304) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 9150566955237920948296) (lf 5033730115) (lf 5033730115)) (node (lf 1827035) (lf 7453223277486374420500) (lf 1827035) (lf 1827035)) (lf 3260753))) (node (node (node (lf 40134926082057) (lf 1026932871938015243) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751766537) (lf 7822320301741961707564) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 1103496268921569316) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320978986) (lf 8781442900588476366880) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 29139004465171) (lf 7084387477402337886232) (lf 29139004465171) (lf 29139004465171)) (node (lf 12886352044) (lf 1117004865827602484) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 6494001586253917896712) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 891813892698193962) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 7822320309438543102010) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691792317210304249880) (lf 7674566187574735667212) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277083)) (node (node (lf 12953329821) (lf 1116992771199516712) (lf 12953329821) (lf 12953329821)) (node (lf 55530505150531) (lf 8486529206778466173004) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005126304) (lf 7674755343157132083220) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 864774695634010119))) (node (node (node (lf 42334217805837) (lf 1026943867054456843) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266125508770) (lf 9150566939844758159404) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829040083011) (lf 16443179096) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726093) (lf 8191264183819008819232) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525703317) (lf 9150485864056349065240) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557064724) (lf 1053967664244621364) (lf 3557064724) (lf 3557064724)) (node (lf 1728595) (lf 7453340364479616499720) (lf 1728595) (lf 1728595)) (node (lf 140753462083774) (lf 7453376415266868084784) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 981886983818403986) (lf 9150449837458353291292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576148527) (lf 7822320312737077985344) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7305703363693911605260) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 15235063971) (lf 1008916274136809512) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7453277321781414592534) (lf 15504007331) (lf 15504007331)) (lf 126450682626059))))) (node (node (node (node (node (lf 155653) (lf 954857684640038919) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 954875276826345512) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 9150612001129799385178) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 7674755344256643710998) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 1035953265466703883) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 134704133767248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1067481769849749676) (lf 6494001601647080685604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954846693886673028) (lf 8265096191712208519192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 531458844581576742) (lf 7379535399074901999670) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107586579) (lf 7453376393276635529224) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 1071961177267748926) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 9150503900445091135552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 909828289194442764) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801))) (node (node (node (lf 106663500726404) (lf 900819985864507403) (lf 106663500726404) (lf 106663500726404)) (node (lf 1026915284114751620) (lf 1035951066443415592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 134702523547656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 765696604954247194) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1450125) (lf 774702701744554008) (lf 1450125) (lf 1450125)) (node (lf 103915460010125) (lf 900822184887795764) (lf 103915460010125) (lf 103915460010125)) (node (lf 43985633099844) (lf 828743704423596040) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 8191246171619522560036) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 774704900767809564) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 8486421108292781178934) (lf 106115288719513) (lf 106115288719513)) (node (lf 48384216432660) (lf 7010429357724455305228) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293449) (lf 936856480538820676) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 9150611967044938924060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 9150639008433912496192) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034767) (lf 7674539170375017906196) (lf 53332690034767) (lf 53332690034767)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 954868679756480523) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375714) (lf 7527091331768779194412) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436416071) (lf 1103489670777962516) (lf 5436416071) (lf 5436416071)) (node (lf 827465) (lf 738678305724858400) (lf 827465) (lf 827465))) (node (node (lf 10403094675) (lf 900803493190074392) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 954873077803057204) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 7674566185375712411656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 7453340380972290916390) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 900805692213329948) (lf 101715094462601) (lf 101715094462601)) (node (lf 34088820228122) (lf 8486529194683838267446) (lf 34088820228122) (lf 34088820228122)) (node (lf 122059885166742) (lf 7305604284502109274124) (lf 122059885166742) (lf 122059885166742)) (lf 3227925)) (node (node (lf 35736342732825) (lf 123151745187880) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 9150611991234194735176) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 828759098391920660) (lf 53332287299617) (lf 53332287299617)) (lf 3162463))) (node (node (node (lf 9740205152083657170950) (lf 1008922871206674439) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 58827831877675) (lf 7822338316140471222316) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 134702523875376) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900137643) (lf 101165807894560) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46732801155093) (lf 8486340027006813945880) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 1053958868151468084) (lf 3557187603) (lf 3557187603)) (node (lf 6510223439) (lf 7453250292487068925960) (lf 6510223439) (lf 6510223439)) (node (lf 1941725) (lf 7674755355251759988778) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 7379535384781250838556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 8265096210403906191418) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 738667310608580620) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 123708011454617) (lf 1026922976333217832) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 8412697198885266473044) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 6051252714582900473878) (lf 7181475939) (lf 7181475939)) (lf 1116978477548142599)))) (node (node (node (node (lf 286731) (lf 1026915279751708683) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 981901273039798312) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 8634103170363527299168) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 7010483408616565243930) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293049477) (lf 1053968763756265483) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309604) (lf 837769590141796404) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314784459) (lf 5903588682303826657288) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 7231889378995314442276) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650343447) (lf 8265123213309972791320) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 909801897425715208) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 15944663597068) (lf 8043735265026314502172) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819325111) (lf 8486457142587358347328) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 7453367388276404027404) (lf 15101305051) (lf 15101305051)) (lf 3162431))) (node (node (node (lf 2483101701) (lf 954863182198259723) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1053967664244621352) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 1103512759717183496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857387704486) (lf 909828290133966874) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1712265) (lf 954846689523728408) (lf 1712265) (lf 1712265)) (node (lf 8707709976289488486540) (lf 1008908577555300404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 7453160220494521352200) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 48930482233367) (lf 864776894657396764) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565532897432) (lf 8412670160794827784246) (lf 105565532897432) (lf 105565532897432)) (node (lf 1098999269653364884) (lf 7674512144379207122956) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244301)) (node (node (lf 4228128799) (lf 900814488306286632) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 8043735289215570313288) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1576312652513886238) (lf 7231844334202947633172) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 1053947873035026443) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 8486322023603420708908) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 1103472079396962336) (lf 4899528713) (lf 4899528713)) (node (lf 991305) (lf 747685504979615776) (lf 991305) (lf 991305))) (node (node (lf 12013723795) (lf 1035911484024455192) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 1117002666804314164) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 6272631650169745866760) (lf 7449747535) (lf 7449747535)) (node (lf 8121147481) (lf 7674755353052736733222) (lf 8121147481) (lf 8121147481))) (node (node (lf 101715631349897) (lf 1008892084880834588) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399583387) (lf 9150620988537844842550) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 6051252709085342334988) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 10625612834976808796184) (lf 136347495333928) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15235342531) (lf 8412670172889455689804) (lf 15235342531) (lf 15235342531)) (node (lf 53332220182560) (lf 936849887495585812) (lf 53332220182560) (lf 53332220182560)) (lf 3318163))) (node (node (node (lf 13490135177) (lf 1117009263874179079) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 134701986283568) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207851638955) (lf 8781532972581023940640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122309) (lf 8412580072309605793816) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 1035947767908483124) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 792708307113869320) (lf 6510223433) (lf 6510223433)) (node (lf 17248936159) (lf 909828291610361904) (lf 17248936159) (lf 17248936159))) (node (node (lf 102814874558611) (lf 8486340029205837201436) (lf 102814874558611) (lf 102814874558611)) (node (lf 864795044787617948) (lf 9150566947541339553850) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 51683154018330) (lf 747674509863337996) (lf 51683154018330) (lf 51683154018330)) (lf 3309861)) (node (node (lf 2617548835) (lf 1008911876090232872) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 8634085149367948017748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 8781370837496880168982) (lf 7181459491) (lf 7181459491)) (lf 100059182333963)))) (node (node (node (node (lf 548899) (lf 105557411659787) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1053958868151468072) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 8634112179761805312100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 7674566195271317061658) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828892453707908) (lf 702645107438092312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292645) (lf 954863182198259764) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491853515) (lf 6493884492663606050824) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040943847) (lf 828759099465662500) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632915856673923078) (lf 8486511163792654336024) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642841239) (lf 7822320307239519846454) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 5534689831825006821388) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 114361558040656) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584112) (lf 8634058116775067467840) (lf 4362584112) (lf 4362584112)) (node (lf 15101305045) (lf 6493929535256949604372) (lf 15101305045) (lf 15101305045)) (lf 3309887))) (node (node (node (lf 4630618117) (lf 1116992771199516683) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 900814488306352172) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503777987) (lf 134702523580428) (lf 15503777987) (lf 15503777987)) (node (lf 843877) (lf 7453376403172240179226) (lf 843877) (lf 843877))) (node (node (lf 936845490254872712) (lf 1053925882802274328) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 3288719399) (lf 900825483422728244) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 693629115311538184) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219))) (node (node (lf 48929945329673) (lf 1008892084880736284) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 8265123229802647207990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14967005383) (lf 5682272791614206427148) (lf 14967005383) (lf 14967005383)) (lf 3162383)) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 8634031099575349706824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321435) (lf 6272631656766815633428) (lf 15101321435) (lf 15101321435)) (lf 3178833))) (node (node (node (lf 319495) (lf 1035937872303685643) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 8412580083304722071596) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 134702523777060) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 7231916398394055458848) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 8264961083723387158552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 1026932871938015284) (lf 4362477609) (lf 4362477609)) (node (lf 6375989319) (lf 738665111585325064) (lf 6375989319) (lf 6375989319)) (node (lf 16712106168) (lf 7305703380186586021930) (lf 16712106168) (lf 16712106168))) (node (node (lf 828746454143238280) (lf 6863008536317934354460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 102816351084699) (lf 8412580091001303466042) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287234073) (lf 7231844329804901122060) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 10805813401) (lf 1008906378532012072) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 7453367392674450538516) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3252619))) (node (node (node (lf 352267) (lf 1053962166686400523) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 9150539918246993887276) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 134703463465030) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 8781541979780278698016) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108257235091) (lf 8265042148516679974936) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557179428) (lf 1053965465221333044) (lf 3557179428) (lf 3557179428)) (node (lf 15101206733) (lf 936849886690279432) (lf 15101206733) (lf 15101206733)) (node (lf 17181819102) (lf 7231979457584931782704) (lf 17181819102) (lf 17181819102))) (node (node (lf 102265051635858) (lf 8265006121918684200988) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244511) (lf 9150611983537613340730) (lf 35738356244511) (lf 35738356244511)) (node (lf 121510733439179) (lf 765688908372852748) (lf 121510733439179) (lf 121510733439179)) (lf 3260711)) (node (node (lf 11208532131) (lf 918844280247222312) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 9150611997831264501844) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7453232285785140805654) (lf 15369789603) (lf 15369789603)) (lf 123151745089543)))) (node (node (node (node (lf 1597573) (lf 136347495333895) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1035947767908483112) (lf 125905692565667) (lf 125905692565667)) (node (lf 43435608825923) (lf 1103458883646619656) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449927719) (lf 828753601236353050) (lf 7449927719) (lf 7449927719))) (node (node (lf 647215) (lf 8412417942723020161048) (lf 647215) (lf 647215)) (node (lf 103915460059301) (lf 1035927976698888244) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 7674476113383164837896) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 8191147092427720228900) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282175639) (lf 8634103130781108699160) (lf 12282175639) (lf 12282175639)) (node (lf 855785096552530070) (lf 8633977046484216512566) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48933972254741) (lf 6124985642184786214924) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 7674755366246876266558) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 8486511165991677591580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421881) (lf 9150593972437638709312) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832803997) (lf 828747003763834900) (lf 14832803997) (lf 14832803997)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 1116994970222805003) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1103512759985618956) (lf 48933166964805) (lf 48933166964805)) (node (lf 843817) (lf 828752502127362080) (lf 843817) (lf 843817))) (node (node (lf 5570207763) (lf 8412490000317058220056) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 1026926274868150324) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 828750301493461000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134155586912434) (lf 936849888703545382) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 84122774184073) (lf 9150359765465805717532) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899888326) (lf 6493947545257412608012) (lf 14899888326) (lf 14899888326)) (lf 3293455)) (node (node (lf 1318945) (lf 109955995041832) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8412724213885960978504) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 828753600833699860) (lf 1843297) (lf 1843297)) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 1035940071326973963) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 8043681230626878980140) (lf 3288670217) (lf 3288670217)) (node (lf 5436416009) (lf 134701180977188) (lf 5436416009) (lf 5436416009)) (node (lf 60480320782378) (lf 882806692772347936) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 46731190509587) (lf 7379535382582227583000) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 981901273039798324) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 828753600028393480) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105533) (lf 909828291207708714) (lf 2105533) (lf 2105533))) (node (node (lf 32437673631771) (lf 8412535038512355262492) (lf 32437673631771) (lf 32437673631771)) (node (lf 846779546229620890) (lf 8043681238323460374586) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691900403601361141784) (lf 720652912099065868) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293467)) (node (node (lf 15100813469) (lf 900822184887795752) (lf 15100813469) (lf 15100813469)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564843680) (lf 909808494495481876) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1008889885857349639))) (node (node (node (lf 9887652997285959254020) (lf 1035951066443415563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128654404575394) (lf 8412724198492798189612) (lf 128654404575394) (lf 128654404575394)) (node (lf 58829979623499) (lf 134702925807678) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 8781559994178788212768) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1117018059967332404) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 7305793433487435923464) (lf 6107603027) (lf 6107603027)) (node (lf 15973728446) (lf 7674755358550294872112) (lf 15973728446) (lf 15973728446))) (node (node (lf 119859250946194) (lf 7822320292945868685340) (lf 119859250946194) (lf 119859250946194)) (node (lf 34638576148511) (lf 8265042170506912530496) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 7453277316283856453644) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 8412724223781565628506) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 792716003695263766) (lf 15772442819) (lf 15772442819)) (lf 136347495235595))))) (node (node (node (node (node (lf 286725) (lf 954857684640038923) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1008918473160097832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 9150621008329054142554) (lf 125907571875973) (lf 125907571875973)) (node (lf 55531914428452) (lf 909809594007109654) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 11611119757) (lf 1053967664244621323) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1103512764549021776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 8412670144302153367576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531458844581576726) (lf 7527109351664846848054) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1745107) (lf 7674737322161552801800) (lf 1745107) (lf 1745107)) (node (lf 17249018049) (lf 909834889216999492) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 8043735284817523802176) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 936849886958714892) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569))) (node (node (node (lf 1089541) (lf 918834384642424839) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 1053965465221333032) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7231916395095520575514) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1712269) (lf 83566373699608) (lf 1712269) (lf 1712269)) (node (lf 6936768500368374268044) (lf 918836583665713204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43985633099788) (lf 7453151213295266594824) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 7674755351953225105444) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 85765396955164) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 117112149942421) (lf 7231790286609372577804) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 936857580050448454) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 9150620974244193681436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744801) (lf 7822338331533634011208) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034719) (lf 693635712381304852) (lf 53332690034719) (lf 53332690034719)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 1008911876090232839) (lf 13221601413) (lf 13221601413)) (node (lf 15436529831) (lf 7822239236948668891180) (lf 15436529831) (lf 15436529831)) (node (lf 44535120453641) (lf 1103490770289606676) (lf 44535120453641) (lf 44535120453641)) (node (lf 827433) (lf 828753601639006240) (lf 827433) (lf 827433))) (node (node (lf 12013707411) (lf 981868287690702872) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 981894675969933364) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 720650713075810312) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7453367402570055188518) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 918820090991247388) (lf 88520954912905) (lf 88520954912905)) (node (lf 32438948806682) (lf 8634103147273783115830) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287332425) (lf 7453178237092054122508) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 53328528777241) (lf 125351036878888) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 9150620998433449492552) (lf 15235326147) (lf 15235326147)) (node (lf 53332622901328) (lf 7010555462912068419604) (lf 53332622901328) (lf 53332622901328)) (lf 3211615))) (node (node (node (lf 10268778629) (lf 1008922871206674443) (lf 10268778629) (lf 10268778629)) (node (lf 58827831894059) (lf 8265060173910305767468) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 1103490772168654896) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962059) (lf 1071957877122252832) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29139004465157) (lf 8633913979596758794264) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 1117009263874179124) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 828759097586614280) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 909820589123387434) (lf 1941693) (lf 1941693))) (node (node (lf 85232590831888008332066826) (lf 7822257242551085383708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 6494001588452941152268) (lf 50033349713947) (lf 50033349713947)) (lf 3326241)) (node (node (lf 15101075617) (lf 1116994970222805032) (lf 15101075617) (lf 15101075617)) (node (lf 46734412128261) (lf 9150566961834990714964) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181492323) (lf 6125039690877872898070) (lf 7181492323) (lf 7181492323)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 1053936877918584843) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260036) (lf 7231844337501482516506) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112710479093893) (lf 1117019159478976519) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309580) (lf 864791188308672564) (lf 26391299309580) (lf 26391299309580)) (node (lf 129207314768067) (lf 6051162634893771505672) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927727) (lf 7305676355290286866468) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 8412697165899917639704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794259) (lf 8191264170624869285896) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 17594132365324) (lf 8265096193911231774748) (lf 17594132365324) (lf 17594132365324)) (node (lf 105565935583414) (lf 8634031095177303195712) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832853205) (lf 7453376395475658784780) (lf 14832853205) (lf 14832853205)) (lf 3211583))) (node (node (node (lf 4630585349) (lf 1035927976698888203) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1117018059967332392) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512067) (lf 1103463281961631756) (lf 13490512067) (lf 13490512067)) (node (lf 127008761233574) (lf 936849887898239002) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1450145) (lf 1008889885857480728) (lf 1450145) (lf 1450145)) (node (lf 8707709974640019669132) (lf 1026922976333217844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301387) (lf 5903651732698609958920) (lf 121510062301387) (lf 121510062301387)) (node (lf 64877763379250) (lf 7453250308979743342630) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 48929945346057) (lf 900805692213231644) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 1098995421161226388) (lf 666609716570521612) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260685)) (node (node (lf 6375612447) (lf 918828887084204072) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 8265096218100487585864) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12913153249393756454942) (lf 7453205263087864905748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 1116998268757737483) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 8633895976193365557292) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 134702523744288) (lf 48933703852101) (lf 48933703852101)) (node (lf 991273) (lf 8191102054232423186464) (lf 991273) (lf 991273))) (node (node (lf 14161207443) (lf 1116976278525083672) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 954875276826345524) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302214727) (lf 6493992579054663139336) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 909818390100131878) (lf 8121139288) (lf 8121139288))) (node (node (lf 6789122479188201341064) (lf 1026906483658752028) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 9150639002936354357302) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 6125039685380314759180) (lf 48933972287513) (lf 48933972287513)) (lf 3277079)) (node (node (lf 10625756950164884652056) (lf 900819985864507432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 101165002588180) (lf 123710025212113) (lf 123710025212113)) (lf 3342687))) (node (node (node (lf 109961364447364) (lf 1117009263874179083) (lf 109961364447364) (lf 109961364447364)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514207752328) (lf 1103512762401538096) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458690250) (lf 7453376406470775062560) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 83417800140907063963435012) (lf 9150449835259330035736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1117012562409111604) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502292552) (lf 8781442887394336833544) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248936127) (lf 936849889374634032) (lf 17248936127) (lf 17248936127))) (node (node (lf 120407060603027) (lf 9150422815860589019164) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 8412724206189379584058) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 828755799320117260) (lf 50033282596890) (lf 50033282596890)) (lf 3162407)) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943859833552900) (lf 9150593983432754987092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023779) (lf 7453223278585886048278) (lf 15504023779) (lf 15504023779)) (lf 102258474024971)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1117009263874179112) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 9150621013826612281444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 720660608680460314) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 253963) (lf 702645108243398680) (lf 253963) (lf 253963)) (node (lf 103915728511147) (lf 981884780365135924) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053962173263995074) (lf 828739306377019400) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040935654) (lf 7305703376888051138596) (lf 16040935654) (lf 16040935654))) (node (node (lf 10256632915856606773254) (lf 8634085116382599184408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8043681236124437119030) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 999913478834339920) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 8265123215508996046876) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362584096) (lf 9150566950839874437184) (lf 4362584096) (lf 4362584096)) (node (lf 15101305037) (lf 828744804740546580) (lf 15101305037) (lf 15101305037)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 918836583665713163) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 954857684640104492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126457260597442) (lf 1103490769752735756) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121016421) (lf 7674755346455666966554) (lf 8121016421) (lf 8121016421))) (node (node (lf 1204243) (lf 1116976278524985368) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 954868679756480564) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323589) (lf 6051252706886319079432) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 1026906483658653724) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261784) (lf 8412697182392592056374) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967005335) (lf 7453160222693544607756) (lf 14967005335) (lf 14967005335)) (lf 3211535)) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 6493992585651732906004) (lf 15101321435) (lf 15101321435)) (lf 3211601))) (node (node (node (lf 581639) (lf 1117002666804314119) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 9150449846254446313516) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 1103490771363348516) (lf 4899512329) (lf 4899512329)) (node (lf 61030076604459) (lf 7453277327278972731424) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 8412535036313332006936) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 1035940071326974004) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 8191093033839028895752) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 7453277332776530870314) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635278472) (lf 7379517370382741323804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221098) (lf 8486367067296275890234) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769369) (lf 7305631306099873546252) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 106113677893785) (lf 1026920777309929512) (lf 106113677893785) (lf 106113677893785)) (node (lf 42336097181763) (lf 8634085144969901506636) (lf 42336097181763) (lf 42336097181763)) (node (lf 1013431976714698912) (lf 7674728321559367811092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075))) (node (node (node (lf 614411) (lf 1117012562409111559) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 8265123224305089069100) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 134703731900490) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071985919098699946) (lf 7674755349754201849888) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525670547) (lf 8412616101106624823320) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179412) (lf 1117015860944044084) (lf 3557179412) (lf 3557179412)) (node (lf 15101206729) (lf 101164197281800) (lf 15101206729) (lf 15101206729)) (node (lf 17181819070) (lf 7453340386469849055280) (lf 17181819070) (lf 17181819070))) (node (node (lf 119857237680274) (lf 8412580074508629049372) (lf 119857237680274) (lf 119857237680274)) (node (lf 35738356211759) (lf 9150620990736868098106) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733439131) (lf 828759097855049740) (lf 121510733439131) (lf 121510733439131)) (lf 3309863)) (node (node (lf 11476967587) (lf 954873077803057192) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 8634112170965712289876) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 7453250300183650320406) (lf 15772475619) (lf 15772475619)) (lf 123151745089547)))) (node (node (node (node (lf 1335443) (lf 136347495333899) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 1053962166686400552) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 1103463281693196296) (lf 56629748359235) (lf 56629748359235)) (node (lf 6912794663) (lf 7453232287984164061210) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105864873558022) (lf 8486204919017992585240) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 95119232770189) (lf 1053942375476805684) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 663601) (lf 8781442902787499622436) (lf 663601) (lf 663601))) (node (node (lf 12282159251) (lf 9150611964845915668504) (lf 12282159251) (lf 12282159251)) (node (lf 828762948696850582) (lf 9150485880549023481910) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48384216547396) (lf 6272559594774731063308) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211529) (lf 909831584239665214) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 8634085118581622439964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421857) (lf 8486529200181396406336) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832738461) (lf 7010456383720266088468) (lf 14832738461) (lf 14832738461)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 900825483422728199) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1103472078591655956) (lf 4899528773) (lf 4899528773)) (node (lf 8121016393) (lf 7231862355198526914592) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812127763) (lf 9150359763266782461976) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1035933474257109044) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 7231844327605877866504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 101166210547750) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462613) (lf 819740897712701468) (lf 101715094462613) (lf 101715094462613)) (node (lf 32439015923739) (lf 8486511180285328752694) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899888278) (lf 828747003226963980) (lf 14899888278) (lf 14899888278)) (lf 3326223)) (node (node (lf 35736342749213) (lf 112155286732840) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570650179) (lf 8634085142770878251080) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018385) (lf 7453232284685629177876) (lf 53332690018385) (lf 53332690018385)) (lf 3227993))) (node (node (node (lf 9740205143286557491204) (lf 1053954470104891403) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 134702523793446) (lf 5973286921) (lf 5973286921)) (node (lf 58830449360938) (lf 891813892027105312) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 46732801122323) (lf 7822257240352062128152) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 1008922871206674484) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 7453232278088559411208) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007277) (lf 1071957877793341482) (lf 2007277) (lf 2007277))) (node (node (lf 50029725442067) (lf 8486322014807327686684) (lf 50029725442067) (lf 50029725442067)) (node (lf 855786745484361882) (lf 8265042167208377647162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987383320) (lf 828752500785184780) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178785)) (node (node (lf 123708011454621) (lf 954865381221548072) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214430625952) (lf 936830092259754004) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 1035911484024225803))) (node (node (node (lf 9887797112474035109892) (lf 1053965465221333003) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 128655344107691) (lf 8486511174787770613804) (lf 128655344107691) (lf 128655344107691)) (node (lf 58829174300739) (lf 1103496271203270726) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906676941) (lf 936836689329520672) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 8412634115505134338072) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 1117019159478976564) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933443) (lf 7453367386077380771848) (lf 5704933443) (lf 5704933443)) (node (lf 2105593) (lf 909823887658270768) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 9150485886046581620800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 792710506137124876) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 8486511200076538052698) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 936849887629803542) (lf 15772442787) (lf 15772442787)) (lf 94561490010123))))))
set_option maxRecDepth 524288 in
private def p40314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba84ec1b300e60154160909d1dae37ec19e81f3017e428613887138e261dfa84ec2c100aa06cc039909d067a07cc138877f0faa1d343b98fc3213f094465680bf022d427616081b3213737dc672825121331ddc805c12f1dcd10767628ef71c663b8467d8e031b16015415a807303e609440d880bf00520a1c136900b0efe1df43c186190faa1f643e687110e421cdc398801700c2027c04083d7083a138c78c8f1b1eb63c72804ce1f196638a46a38e2300aa0b041288071050e402284bd03704e142563ec878f070540de81b875aa12706cc039805505820c046fd8cad1bee34dc128833d03e600a414382710efe1df43c187d50fb21f3439087370f0e1cc402e8061013e0b5c03e81c509c637ac0588e049ff73fec3cac7cd0f29424636d86e907590ece776825119e50eae1d986dd07551ece3cb87b2a11f1f5c3aa508d80e20a2c019807ca1171f543b58773043618d411c5089817204940875087814a0aba842c0210831420e0628024a1030c4c090507f83ea089a83ec4330a811cee04f873b0fa21f2c2d5501fa03e09c22b3c5670d5d1e161458784a0f71cec04f47198e3202023a3c7d10e8d41e63d0871ca0ef1c7403247af85763f0a3d2c7d90f5d1ce604f87350e721f5c3ea871d0f4a017c0048424a0eb1144277507380ca41c680b81d2a0df0c043bb506d84e200440b2506b80520202834d0150efd41962638051077a4192833c05120cb111c2135061a0c2027a831c051088e10aa830c739202a018239fc73f013d417e3bf87d50e9a4176028812b022140ee095903aa0b71cd404f422b845608e282cc051049a00b402e5057867a0dfa3c4d0150f1141560958251056a1dda7e6c051005e115c02f477780a23fec3e68777046e00440038fcc9ff7014439287511ff53f6e028812b02291e4e3e887929faf027c7eb81d28e1f005c04f8fdb0e1d414e3e68782a09b06cc039904c8f3b1f543ce505183ee0ab2827c0c320451eae3cb87aaa09b0dfc0b287950f9a1d7238cc719013d412e022829f209307dc11050478e6e027a822d01703993f9e0fa8fe6a087014403e805f20834054396503f817e043a5edcc0308fa2f6a135c07504d540f6167839aa07701440d581cd021e40e67fa8762a06f1f443c050358f7a1e5c399503384da40c603e902f8f061f34398502d83ca177a815c4fd0aa214827e8cfd10efd40a6363830504a60e52813c2d507291cf639e809e9eeb0b8417b477b8ef63dd416b500983e640247e147438e861f6438f502583ea0882811c3110241408617082f4a03f027c7ed877ca03b1f5c3bd501b83e6188411e50198faa1dca80bc763202b1f54390500f80aa0944807501380a60442808c12b03993fc60298ff0a01f00ac02e500d8fb21caa805c07500aa07cc7fe900984da1dc4803c7d90ef9401602a8ffc9fdf06a40c1809f00fe1c6639a87d70e511c363b787770e1a1c6438e87a91fdd400e39c809e9fdf3fbc03050018faa1e927ffc7770f9a1ea27fec1f304713fee02e8005021d3fe603e82d70e563fde3ec87869fe73fcc04f4ff58faa1d327f9c73b1ed6043a7f8c09f0e721c4e389874d022d1e2e38c878a9fdf00242134fed808a08827f5c7d70e913f560298fd49fd3014c016812b1f7f017404f8fbf0e393f9e18782409fcb1f443ad4fc99f921dba7f1c1b1021d3f863eb876e9fbf1f643ab4fdd83ee0a023d0c7d70f413f6e3ec87369fb31d7c0e74fd79f7e1d7a7eac0bf1fa7027c39c8fd18e261d340884fcf818604823a7c74f0fa21dd27e6c10f00ba3f2e3a48fc98fae1c727e3c7d90e853f1638c877684571ddc04f87190e79088e111801b04553f0e0f982369f83032c0be478585ae027c3c28fbf8fae1cd27dec1f504813eee00e802304413ee6192811d05d60c72369c6c307fa166c29542018d861b4a0ffc1ff04021af27ccc3690b3e3e62368c6bf0da13ede0e385c89f6b02242624fb382c206227d8c4ed0b8d3ebe1638394864f1afc38383270da53eb67b480249f57072c1cb4fa98d86141c2ce80fb0a593e9e06886bc9f4b02c41da4fa3809208927d0c1df0bbd3e7e1ac835b05de09f27cec01f004218027cdc20504f93e660ed808903453d363588f4c9f2f0da43754f958b3619fc20484ba9f270fa47c8c0170f321f5c3854f8f8d82183c372852a9f1b006401084129f1707e40fb835c9f130d747c3c1f704f90a760fb829d04f53e161c483589f0714ec29a80d49f03031c0804f7f879212427bec3c909313dee06181009ef33de431a864317bd3de65ee863917b53dde080801f044d3dd63eb87849ee70d8c1ae478d8fae1e327b8c7031edf0d9c3754f6d8012001400084c90886109408887a71ed71f443a74f6983f207ec35e4f67829204027b2c6b70a7d1f163eb87c49ec7165c2624f6194ae0d8c5ac4f5f8d7e1b4a7aec4ef0f421f5c3da45d38ba6173c3754f5787863d5a7adc4611eb30f0421b4f57895a12427aac6c70aae1b3a7a9c6830d663d462cf836b0dd53d3e3598f4d86d23d2e2cf86ea9e9311f42b44f4783fa09ea7a2c47d0cb93d0e35986831e83165c3754f3f88fa15ba79ec6291e5d3cee06480d303413ce606981769e6f1adc120862e9e6b1b1c367450d8a1614340124f338d9e1a9c17a4f3185ce0dc41a04f2f83fa0922796c2d305193cae27484ed17b1) (ReplayFast.packedGroup 6 0x1b2435741418cfe1baa06cc11102821cd406c8e291d663b5c6be807303660b0419e81f304e21e0c3e6875d0ec23bb40cf8e5721463724390c13f02410cee09b81ce833f050c09040d9856e03640cf8e1f1966351c7118e1304a201c414381f304da3c6c818419f8366067c02a833b19ca35cc728825100520e4c0c190a70847411402e433b856e07cc80490770241067e03982b71d5e337c7258d6b067a060c01482870e99036606c8e231ae642847578ce50276370c090801f0032067c0f68e91213e06147578ce500e600ac807871f0fb21cac03e82830441067e84f818504a201540d98073005602ec15b900f0e3a1f5c38587550ede005c0b281670a060cec84e40d982760adc03a84231b46387c6598d47005607cc128828704da1dfc3c187d50f9a1c84398900f00fa048c06c81210042067a211c07502760adc0d9833d215a07cc138877f0faa108c0908123028638d2211c2b700ea0cf40f982710efa1f6439b877f0faa1dcc390871100aa06cc01080b71fa242bc128809f1ffa18646ec81850056005c0308423087210dc6c74dd98c3234ac014801700c2108c21c84371bb142be6538185193542b603a8d6b1b7e0a1c05d818504de40dc0b2413b82763f3a39ac1110e6a38a47598ed700e606cc19e82c103e609c43c187cd0eba3bb40518e572146372409f90a31f9e3722851c073017606040b247358282044439a8e231d5e33940d980a31ca20e4c8518dc31f9e42ae09f8edca0e7171422d9072a15317f401250a7826e3b9a851c1310302411480750a182863b7284fc1351dcd427602a8017046e08e42f483030d5d1cd60a081110146427485090091966384c39a8da3027e38b2804c1f300ea0adc0d9833d214609c43be87d90f1e427c09f90091cc1427e19e81b3056e427a850c2b719be387c72581b3067a0e4c81f8dbf027e3aea84ed09d214232cc70987351f9e368a852c1371c711cd61c981ad00aa01d415b8131201e1c7439087d70faa1cd43b1809f03a613940538e36a143428c7e790a0a1470adc03a81f3067a09c43bf87d50ee61c84388805501763f440c08cc304a200ac7fe801700c218641db841f087210dc73750a1856e01d40f9833d04e21df43ec878f0366427e8048daea13b0adc66f8e1f1c9606cc19e8393207e3f3c6df503f826206043ab81cc9c6b1c84679900f1b951e1e34f8e36833f07cc02a80750efe1f5438887210ee6005c0308ffd083e10e430c84371c690506088819f1c523acc76b807303660cf416081f304e21e0c3e6875d014235f43b081411cae060c7e880bb207e37220a0c14102411d8603980b7018605940c28dc8833f04443b08787015239441c980a1212e3b720cec19f0dd2067284dc027007e3a44125828b1ff1425e0a28fcf212b094c6b98dc31ca2388c0c18ee7026622a444a83690339422e02a908b0efd1e1e15b807503e602a405090951a8e384c143826d0efa1f643c38253206142560f982b7212a361473082870306417a84ac2b703e641dc0a28120a0ef02dc0618fd120db41b40c181811a5541b66ac81851b5d417e03a833d04e21e0c3e687311fa2001403e5031856e40c281fc13d024140c61c982d69fef0a1c1428d629fa301d40d9833d212e05923b0c2b71d5e387c03a81b3067a02a472580a11ad60a1c0c1826f0f061f34398875d207d1d5e03a87650ec21f443ec87810eae41b278dcff70ef91d36818826e822304443a68ec51dee38cc7708e0300aa0ad403981b103e602a473480a11b160a1c0c1826d0efa1e0c3ec87cd0e6e1cc404f807d004e00d40188f199e32374c780814b00de02b42318f1d09923c6a3a6c74d1c523acc76b8dfb00e606cc19e80bf00aa0b040f9830121411d360508fd10e9a388c6fb8d730152394481cc393030640e482bc12d1dcd40e60d98713207207323a6c2b700ea07cc3a68de11a6e06cc19e828704e21e0c3e687310eba02a46f58183207f01f400281648e9b07cc03a82b7036e0c04054874d1a8e384c143839304da42543be474d860206dc0f98075056e0cf4138877f0efa1f543ec874d0f1e1c4c82b812307220e4c7f6c32d1cc13f4615b8eaf1c3e37d46b5807503660cf405f828704de1e0c3e6875d02ca060c0548e4a8e2706cc02a8301207d10760298fd0822310743898ec51dee38cc67d8e03017e06c405181111cd11d2605f81b10e3a1f5c3a4905c822304ac1288055014e3c740888f1f0e92116c3eb90768eb7008c01082291f2a041a389c41d0e263acc7578cdf1c3e37d403a833d036602fc3ad81650146392c0c08dbf20be010c03a82b704e209bc0f581ef05060884744475b867a01d415b875b0fa21e04138826f03d607bc1418fed1d11424e05f81b300a20cf415b81170ea21e541c24713883a0b0438983011bc237ec6fb807303660cf40f982710efa1f643c780a31bd640261c983808e271c4c6598e291bc206dc82a80a31c251c4e160805500e606cc389833d03e609c43bf877d0faa1f643a687730f1e3f0c82b83b3072240246fd903f02460cb2804c1b300aa427a389c1b30582426c76b441d883a1c4c8048eb31d5e337c70f8df51ad60adc03a833d036602fc143826f0efe1f543a68051022204bc76750098602424c6f04713883a402420e8073036642747598eaf19be37d46b582b7067a014405f82870e26)) (q (ReplayFast.packedGroup 6 0x48c0a181491bea36fc0d880bf030a01f43968fe99fea404a3a5c3a31ad600a402880751fd204446fa832d03620bf4767812f0ede1d2c7b5900d0e4641ec040805f09ba02c47664fe9874635ac0148dbf030a01f43968ff5065a0bf41888df5024e1dba7c0c25d19bd3bde1e383c50d793b8e0da87c29d470174701cfcb0edd318e38085b90de91e3e02e87618e3a1d6e7f5901283371dac3bf409f813e0bf43ad819b1dee38a476b82bd067a06cc0f983b384e21e043c9838483371e3c3ad819b07663b8476e8d731ca20e4c711818303661d8467282510052429c21147619ae639441c98e2303061d84748807318c60ad484d90391bee051470190948ec30ad412587609c07030c0a28101020a167428381a31ed20dac3e7476180660a2c7bb43b38eb6027c17e81f3056a1e3c1d9877f2032094c11b43b384da3a8c1438d4683371d6c1d9819b04a202a4672419b813e1d6c1d98e230f1e35cc7c08ee10152339476e8029036601cc15a805503361dc47e2900d0e4a1cf403087611d223fa403f84dd01623b923b0c0291f8a1c9403087710e3640340f6828b04361f441ef823b89d212920cdc30d028600a40d9807318c60ad402a82fd046e08ec0f5801103da3a447f48ff91b86030c0248761020a066c28386bd1dc6411c8068e0300f93b8e2838ee3050608a4305852a9dc71864014807d0e5a4054030842109c614ac7718f5b1dc93ffe27e8ffd87ba147a7fcc0291ff21c7438f908f1f8e0594810909f01dd3fe684f805c9fd305fc0c28fff1b853e067708df70152339412882fd056a06cc054909919c90ece3ad82b50f1e027c17e81f31fd23ff40f982b51d461dfc3c090190f2608dc1288ff904a2092c0f9877d059e02a464d8cd307663e040bf90af1fff030c3b04fe98eb607cc15a878f013e0bf47f48ffd9a8e0a1c054826d19661dfc12890190ee53fa60f982b51d461dfc7fa9019046e09447f48ff9815233ea7f4c251036602a47e88cac9d4709c4136833d050e362a3c7c75b013e0bf4050878f1dee38a476b8ceb057a0cf40f982710efe406412a82369ba704ac3b7478f81421d6c04f82fd0f1e388c7708ce50366028c72883930faa1dec6fb8dc32156429c6e94e0385061f3a6e9c2fd0faa37dc770839304a20ad47018237000e07b46e984229c070bf43ea8df71dc20e4c3ba8fc50eca1c940e690591ba705fc7f48e908f1f1d6c15a80a100aa027c17e807503e6028c3c78cfb1c6639a412887d5035217a43b98e031ba61dc43ba8fc5200e1d94392873d04da0a14751811d1fd205fc3a68065039e029c2708f1c8f1f07cc15a82fd1ff209446618cb307260cf43be8271200e1e3a7fcc1f3056a0bf43b987710eea401c3c98271067a384c1c981ad07053fa6061804502013f8e05d8f1a9d8b3ffc213475b813e0bf470f8ec51d5e3acc19e82bd03661d6c6b590ad050e09bc3bf878120a640547fa87930e621df41c98e4b1d7602a466f80290fa201f40bf8fd11bea030c3b08e890162095c76684e900c13f4605f81168eb7387c76281b31d5e0af419e8eb3013e0bf40508cdf212637d40518e4b07260dfc7e8878f1b7e401c02180c304e209bc0f5801103de0a0c012904d1d1205fc04a80a70eb53f460d4903e9f870144839475585661d527c0c2bd20bd1d6e00e875a9eef01c47fc478580e21e1238cc0710e3108ae02a822a8e1b015c3864f6783563fa278dc2bd1fa13c6626c85b29e03015c80d4e3580e2410a6ecc0491eed1f660d590888faf06ac82e47d5835641523e9c4c920cd1f46038906a8f9f0124110406180a2018202ec05100b9018e028806280bf014402f406580a201920b2c07302c908de02a8236810301c4040426d80ea09b20b3c07302cd05ae039816a8853015c214442780ae109a03ec07100f9121e03b8486884b015c212442d80ae10b2215c057085505a60398168847b015411e423980aa08e211dc0550475045e02981168227014c089411580a60452087c053021d121603b848480ff01c403f408380e2020a3e6c4eb094909c603a827084df01d413747cb82864202388c7d50e211efe3ea87be8ed71f543b547458faa1d123e1c7d720b51c2e3eb870a8f5b1f5c3d647978f2e1f3a3e0c7970f851ef63cb87bc8f3f1e5c3cf47af8f9a1f4a3b6c7cd0ed91e6e3e887ca8f071f443e047658fa21d923b4c7d90f351c6e3ec8768802f1c6c00b47178e2e005a38ac715002d1c4638880168e171c2c00b442380a2108a3bec33d03660af41bf477b80a206a4098825100560604211477380aa1eba3b7c0bf00a63f8a3b0c0491ecd1cde0d490a28e6b01247c046118d821842296c6c30a59183e360860e8c2f1b0430b46138d82184a30ac6c10c2914ce36185328a5f1b0c297452b8d8614aa298c6c30a611b5635f86d4822304fc82740d98e021baa04fc11101b23b1477b8e331dc2015415a807303e61cd473481a90ec2362c143818304da1df43c187d90f9a1cdc398809f00fa009c014803500623c6467d47619dee1cd47348e331dc2028467d85e91ba63f3c09f8f008eab1dec136474d826e3c7a2f4c251035207cc03982b500aa02ec09881810056403c38e87d70e161d543b780170bd2428a39acee103e638cc0398ef7056a04ec6e980a31b160a1c0188185206517a60b38ffd1f8617a4281833f0e57) (q (ReplayFast.packedGroup 6 0xaae04f80a105563acc7148ceb0146395c669875b014e3bf23a0c74105ea03ba6f7c0bf0f1d334e098812b1b9204446fd475b83521d6c6fd81111b9200ac0c08cd300be1c8c3b28eff1bbb17140e7475b84aa1d6a686cf69044d1d6e05f875b0e3a0194669c45b1dfd0aae050809f05563abc7118ce519a6370c0888df7036202fc0518e51025604446fb82510ec2019422f8ee699a7388c1b780bb0056028c72881810262403c38e871f211e3f1c3c3c73701de107617083408557029c83481f300aa028404f80a30556092c1288cd31966342c66181a91a1a329c0888cad017e42ec0888cad008a0acc20e826d05061f3c1118787003e05fc7654d0d835206048558787856601d485b826d059e07343af906b0f850aae15587868ef70b9c1a142ab81460aac834809f1a1a37bc091877b02221a7c7948e048ef7048c3bd81a905663aa46ee8ec79f86116c1c88ec700c91dee159877b201e0e44763d0af0e3937be82a81111c0e415408880431d8e0a0c6f788b52183088c33c9076a17f0f0420950b58046105282ac69f1d513fb63e1873f0e3a1eac85a42ab8556384a794d0551e513b1e0d481f300aa0acc13690bf0efe3b1c7024ea98bd2376a703c1370256381a6f7cfed1d4e37bc3a4806508b63aa285fc2b300ea09b43bf9007202a411c2718064a16b01840048424a16304dc6ee50698292387a688c7c31fb1139627281ce9a1b39dc0d4814903e601541598075013e41a405080a71a16344409190b11a1a1714835873d0f86414c3af827120be074a826cf8b044134460d481f300aa0acc03a906b0e7a1f0c7e290530ebe08dc136827105fa0a0c142833919a60e3c1c8904d02fe1a740e88d110b8642d285ec17f020d42ee0968d0c8e8b073c3a287628b4b06a43bf8781200e3fd47f28765208e059c0e785a51a1e1bcc68884d72026341485cc53b195942de803906b208d41a60d481f3056602840538ca71a16060405d90a1067242ac0d48055056601d4858838f072207343af87c30d3a132c83450b58de6343a858c2fd062236fc65650ab82663432821c0f10e8f1d1c38a4e778292094c155c14903e601d404f836f1cee0aac85a8d58855739dc1558149013e02c40f982b3208642ac7888d85050e00a4136877f20a64054398806109d21f42855d0b103e601d41b78111215642d614383970ea942c60f982b3216a361414390b1203a09b285ac2b3074642bc8588d2b026a364a858c71d0e520a1c01487d100fa01840c284e91bb5410e0f982b32162410a859c05d00523612858c2b3074642bc38e805d00ca00a46c8845b1b2542be0f98fe1203a08dc13882fd215b0ce41c750439b0a0a1c0149042a15734dc0978d929cef028c73080a3013e0aac73b909d1b5e044473ccdeb025e39e284ec1351cf139de05182ab013e427473081111bd639e40538e77017e06c422d90a38ec20192850c165206e09c284ec0a305563fb40a481f300aa0acc03a809f1b5e02ec807802b0e3a1c7c80e8fc704e240fc0ae87c3014e39dc26684cb1cfa1bcc73d50999ed208a2840cfc90ee5411680a80609fdb0acc1429044855705240f982b300ea0aac091908121323564143826d0eaa1dfc1c89019046e0bf47f65099824607cc15980750152326c1439098a1370bf4196509984da1d543bf8391203208dc17e832d19e542561dc8426a1170e8c19650898cfa0aa2155c14903e60acc03a908121163564661828704da1d543bf905307224064398823705fa0aac8448fec8557356483682ab1b5d422e0f982b30152326c143826d0efe414c7fa90190e6208dc17e908b027632b4849c1b1017e404a845cc9b215e329c155c03100f90a9e15586e7054d42260a58e60a103028c0508cc2a0ef08840fd86749f0307cc15982851f0209b2839c7b509dd41ae26584cd20d3343c3798d10a0bb3dac80950338cf61baa7c0c1f3056600dc8454dbf8ee61d3c3b7474b817606c48094149813e05247258dbf0e953b1e05f8ec69b7f36fc7c04ecb820e02540538f949d8f3fd43eb4e899fd61dba6fac0c90d7936fe75d8e891d8e36fc08890331be93b1e0998ece9d130acc0508d6b050e060c8048e89007e06a403a905d029604440378df5015a014c766906700fa001c01a826d1d8e401c231904709923b2a833c0bf03521cb4394872f1fea423c3b2810f02ca073417e905f86720e441c7505d856635ac1438183201206a46df90ad017600c403e872d0e8b1d1481fd02101dd1d2e0a48e4b013e1d2c66f903f1d75416e0d481810056108a81fd03f1b7e04446fa8ecf0256415682a871d08be019282ac0bf1fd61f5a827c3c1082d413602181090202025400f80a71f2a08a2822c1ef005a410e136906900b940fe02881a9056601d40c08131017600ac02e871d0e3e1c8c84787c31f8e1d940b380f1039e13f42d285688e97052472581a9056601d40508d6b050e060c75d874b024605140a58df51b7e0674029803100fa1ca439780ad00da1f0c3b28ecd125e138627081cea0730a1c15980751eee001c3aa474b9c9635ac143809f0e9604446fa902f206704b4767502f912a22d4452836b203719f41565009806607bc7fcc07d205e09b23a5cd6b050e392c159809f1b7e06740188f77112a0e440928df506220cb20a4c2b3013e028c6b582870152337c0148ebb0e96) (ReplayFast.packedGroup 6 0x29405780b302d20a8c6c58e691e3a095419f438180be410403f433f83060cfc78f42a382d20aec0f9807500aa0cf4138877f0f02401c21090151fea3f943b28793208e093438988a10e62001405d805f11ce358c6c6838107220a8c73084e11e2136366f584e11c09358e72084e11d4d239e6d784e11bb5228683688a11a6e060c6f542a38092030c09f8d7d020a0cb42ce830d03460d7c37382a320ee239a450c17f1ac635f44508d849afb01246b5c0c3027e04026b1cd6303063902210c2bb00ea01543bf9007202a4064823805d00ca401401780290872108430c8d8d1eb2363a3b7c67b0ce91d0606080390e821dbc0558cb28edf0aec0f980ab014a02bc0598c9b1986342c0c181a90ede33ae6568cf302221d5c6538339017642823b7c1a9057607cc03a8055017e428419c8ceb071e0bf43b78f6b20d641ea675c3a119e5334e7f58fd8916b17c430748a1830639823c3c36b03491d5e1d08311071d1d260d481b11bd51d0606082bb03e601d402a80390156029405780b3196633ec6618c9b02d2342c19e81830eae42841388741039e00148038729208e137c03f4381867a0e020b4c1b3035239a2060c0391c3e3abc2f48cdf0e9235ac01487870f1e392c0d488a101663b3422e805f1c6a1c743918261211e1d940b28169039e03042e18568914300e470f85e919be1d246b5878f1c9606a43c3802900a201cc0598ecd08ba017c38e871f0e461f0c806876500fe137c0e7478f815e00e23c3c183015e392a3adc56102d51d5638186f68e93029401c47458b361baa3a0c33d057a423c80e8731002209c2398c33d036605922f4c0ab0071066e0f7826d0336086a2d2c5070da5027e1dc8424807300e47768039013e3b72155c0290306108a0a4c5f10ce9027e01c8e2d0556048c0a481f3056a027c143826d20a601d402a80391cee06a40c18ea90e7a13a4013803519e63c1c0568f1109923c2c231806e855700e4716814903e60ad404f828704da414c39887810eca01d402a80391cee06a40c181cf0e7a13a404184df19e602b4788409f807238b401c8d851cee052401c809f014233cc15584dd826e3c4a19fc45b0b8a019480b81ce855709440d482b5014e3c447638f128073027c15580391d6638a476b8d7d0b4a395c0d4833f19d6334c01484dd1b9204446fd80bf04aa1e3a26eccd309b90cfe6be8eb3057638a472b81830bd23a6419f8111029637ec3a0812d1dfd1d0601f80ad1dfa01bc0c181a920ce1d0401a8ef908c63bfc7b68efa8e8301f403f8283094608841118ef9003e100c082433f9afa3acc15d8e291cae060c2f48dc9033a00c419f81331dfd0cfe75982bb035207cc05d90a1067e3a6401f87411fd61d143a490131bf60514450806f113208cc44f84330d2a18c23a4c2fd0622043c6fd4745912a05148098dfa8bd30a2480445a59dae38a46be80a919d600a42d28dc9022237ec0d882551bde04bc77f45a589ba04d477f44dd84aa1372274c0291ff113760c280bb005207cc15d805d0e3a1c7c80e8fc704da09c4144903e80730aac04f8149056a13a401c8e231a8e07cc143826d0efe405426e8da3022237842d28cb304a200a4095805c8b4b0ad47118d4703e613746d1828704da1dfc80c80750296094c3a2875489bb061c018875a807300e426e8d730b4a04c40958dc3022237da2d2c029030609440d4836f0846017438e871f211e3f1c2d28dc3022237dc05f87d51e6205922d2c0bb0f0d137615a81f309ba00a475444dd8bd234ac08882511a6e04ac3a4806508be364a01cc03909ba415c6fb81111b8604cc77344dd807235cc6728183037a13746fb8311028a169416a909689bb00e46b9818319ca06f426e80311b86052c12985a489bb094c26e48a5894601fa26ec0391ae6060c67281a900e606f415a80550b4a052c0ce8ee700da24bc05690671dca01fc2e284dd1a2116966b98895033a00f481788b505060a2c8608e90807300e40918d91114a1692765c1111a55364609681231b2622960c18253050e07cc15a826d0efe406481c87458ee60e4484d45a59a6e044469581331b25139617e838e8073094c01c44e38b3614b201cc1f3056a015401c84e30b4a02b427245a5993632b40188111194d13962728111029634dc1438183205d13960de906d033a13940188d37028a2252271c03903e606f415a8ea9193634dc0a2811120da067444a403983e60ad402a874509c602b401c44e3817e01cc64d8287030616941364039804e36fc17e81f300e600e40a584e3054e3fdc45244e382963ca201cc1f3035201cc0de82b500aa41b40ce84e5006200e46c88d8d1b2617147b681cf1b1e1d7c23187c309c624ba272c1bd20da06a40398d2b1bb60a1c1368781200e1d9427290468e8b36fc17e81f300e60ad47548c9b1d9602b43a24ecb83e600f40a58ecb1ac63ca619688b507221d5414190c09d97082414282a711493aa60c1875a8e8b02fc0f981a9037a0ad483690a10eb636446958f811b2617143a2475b850e3fe2274c149056a0aac3ad8e231a8e384c0f9828704da1dfc82990150e6202a46598251005201843e884e9016238da3adc1490556027c73b8d731ca202a4672875b201637dc088909f1b851d6e0548ce504a20e8c3ad8df70622050c196475b8052017438e8feb2125052670f81491d5d)))) (q (q (ReplayFast.packedGroup 6 0x3dca43ec5f10cdd21ce2c8848d0b05217608e853e90ab17d4012483b8a4220be35286ce8ff7072c2e647e381fe14c23efc5f50be60092060c0c10fbe16ec43947df8182168c70d40c180e601dc3f188731c461f8c439885d01821bfc448870110fa1b6c03980770ff6155c2a9852b0a5a1f7c42a80f50a7e14f47d483fd027e3dfc0bb8e2c8ff71f8c439885d01821bfc44886dd0dae3cd441788850d7a381c41d838d0dfa0d5c34386690ff62232703c07300ea0d1c35386ce910b01cc03a82dd05d2221242ec07300ee13ec2b747e38fc6223428780c10e0221f436d807700e2160c2468dbf10b9212e28485828fc70304380887d0e06212c36d807300ee01d46d7865f0fc61aac1a3883b10d305c440cc50f0b091fee03b80750cb90d2e1b186ea868b0b4c14740c1903221f4703886910e61d24060885d103221f42db834b0df21bd41b786610ff6224435f83450dd5384e075818c868b01cc03b8071094e0d1426d87e30bb606f40c547fb8c9e1fea1a5c6970de9030640c887d0b6e1bd440c887d0b6e03041a585828183206443e85b70dea03041a5c48d0d2d030640c887d0b6e1bd42c386970df21acc33d86eb069613d406081dd0bb521a640c887d1c0e01cc03b8d8d0ada15bc43485a309f614f42ea8f5b0a55381e03980770b1a16547034dfb86de0e5a6d1c2770ce122161a3883a903322146fd8e1310e638a442588191076368c37586b31b5e1f8c0b885bb0b0920660398075103138a603980751c5220ec40ccdf7103138a670988730712387e2dd86f89c2737ec4428e130fc601cc03b8e1f0dd61b0c711cd8d10d1387e03980770ade01cc03a86ad068e36bc41d83611095384e6fd888500e601dc6c6856d10d2168c36186f90dd60dbc1a24e0584ee0d5a1a2c07300ea0d941a2883a9bf737ec70987e29bf737ec6d7884a9bf7381441d83890df2168c6fd8e1b80e601dc2b64e1380e601dc2ce85931c0f21a46c688729c0b01cc03b8075068a0dbc37c85a30ada37ee4398def0b2221726fbc2e1068d22166f7885d0cf619fc4468deb110937be03b80711b7d37ae03b80751b1d36fe27584a69b5f01cc0388d909b4701cc03883650fc636460e4818a9b1f179432f4d8d89fa15ba6c5c0550f5240047e29003001a08e26b9c0190441358e2c885889ab30cf41c24d378092089a687c25d1a0b0ef42268cfb884e33ae83c806099cb061c03e4cdf856e0e4c1bf4cb38d82089a656c02f04ba115c0304ca78bee19ba473c2b707261cf43ca837e9143128401a80808f9f16640d3478f805e1104213877da0f2017a3abc50f0b051d3606581748e971a0c26145dd8afa3ce22ebc5dd0db6175a3a4c50f0b1a16d42c1474182b204820b4c0c5032205d20a4c03509460202077c679029103060ba817901a6160a01cc039018203bc0558ce5015e429c72840ef818203bc3c78169214a384a2f4c02d00c10f367b487ce82d31e3c06083cd02d203ba26ec5ff215105a60b485e90e82044426e8e6082d305a42f443b38c461af20b4c16902461d04061812105fa1d2415d81f3067a0eca3a4c74d1cd11d067038e788bd317a4098909c8bd342c46d742a38c021af2077c3cd057607cc06080390f1e17a46598cc301de32cc05982a28e63167437542a399e6342c1518cfb057606a40f980750742044465680bf014a326c0c190a106720e3c17e906b1fe10a8e0d481f300aa13a426584c91a1e341485c81f305760cf413887810f2602fc1808f1b038a1df2077ccc30352329c077812519d60a8a38bc5b90ba90f3606085e919be1e3c72581371d9d0f2e1e683cb0d791c4e3d5842489d301d415e833d203d0e963b687168557141c29542a399f63f8c65340ef994e060466140c1818200e415182ab01de0e9476e44e189fa15a21d2c2550742388c1d28dc3022237dc0d880bf014a35cc014805d1d461c7417e908f09d242b40b243a59c4600ac02e871d211e13841d28df689c31d5c19c873709c10e96015805d0e3a3fac3a540ef85463b7415180c1055600e412a8e231dc206cc160906f1bee02946b9802900ba1c7438f8fe1201a13a403e828301de370c09f8fcf05fa108c11b8e9103d61f3a077c05d0e3e3f1c38e908f058206cc8378df701760e94077816506e2108c81044e9830613860578e50884707b482c8fc9046d0e96270905b1ca10aae151803901563392151c0c1007207cc15d874105460aac0528d47005238b41d080b30e26017c38e901d08450aae15581a9074a02bc73043a5855606a40d883a5049a029415d81f3074202bc6ac88a109d10e9615581b503520aec05283a50e92356473d802900ba1c747f090050de639f4310853b1cdd0e9605283a5055606c415d83a1215e1c7402e8029005602947658d36855709541554423884609b2274c4e908470a0c16d42ab814a108c155442189961f0a155c42106de0b1c6c28e61072a0aaa211c0a508420e9615d83a5215e1c74859442183e60aec210827106720e843ab90af071e1c7417e805d1b7e00a469b42a380720a8c7198423035a02bc70944238e820a8c01c80c1014a108c71947139c6e116c71c442384aa351c01482bb03e61084837805d04e209b46f0871d05123f8470d877306e238b42708e13084605fc0c38d7d1b4513861d4814311510cfe38085b90df10a8e3a080c10072) (q (ReplayFast.packedGroup 6 0x2f1432789fca34719443268a2e87c70f941f189f4a34318d43228643178d2f0e5e28639178515f6069857ca33f07b41608236844b07dc112519d8a1216128cdc6bd1dee46662fd8024890b0eec24e8484a32f07f413e4ee186a60c44065838f02fa143c770853ca32b19ec2fe848b0cdd464e015805ca323030c1868720a31f07d4124518d84ee0aa23b4c1d706d21c0c1d7443d83fe090a1f4c44f094600d426483b9087a1e8c80087690f720fa42a584eea3170ee426481490e5a46268008424a30f0b7c35747b38c421eca8c2c59f034d45be0c3916e8ed71cb43b5821aa307166c298518189fa147a8bfc0d7214945f62bf8176a2f706ac7655179844218528bbc2fd1d21352e0c381811a951c5e3808716a2eb06ac8b9c0b9202545c671b8412a2df0a2c03e516d85a60e6a8b5c591098145a63a48176a2cf061c03f51658b3a381a8b1c031030a03c28b0c6b70a61457e2cd8532a28311148a0411585fa04528aec3010fa9456e1458080a2b313ec35e515783da08da8aac2651e61454e1b28176a2a3094415a914f8f863b2c38e800500b94536224845319f9115e22b845f1e4538860f9822a9adb38840c18d6ca00b0aec8024423849a108a8a5c5071cdd342e34a86f6993b342c2508c9ca29305c41748358a28f166c15551458e0a1b428a1c7a720023dac801800b2025450621f8d00a27f17bc308513d8d6e15027f7c0731fdd3846160906e9aaf166c7034d459a8a38440c28d569a8b061c0c08d44a2773fac0874e2d8a0e166c7165139891a19ba89bc683012613127eac3bd090932860d88fd4993f08448104c8b991632846448183193d322e6458c8d030a32ba645c1870302322a67dc015000e33ea894c365225144d61f587690e3d44ce38e87a1084944c634086eaa25f0cb436a512d86521b52895c2d507351e3e1dc878e8abb1c8c3c1855c995733dc0968caa9b2f04946554127824e04ac0988d96824f36a40938de89cf30dac73c51298b2605c40d05127871244961b083b0a247016c65e512184a2093474a511f802a10b288ec6810c2d446e2f7862ea2331c8c3d38447084a002402f4cdf835a337a88bcfcb02291c363868238a22b0ba4889c36306b144462c981a6887b0ee421e84248f670b0c11c47b189a215941dd84a1090a1ec43d990150f3a1ccc03083eb041e0202887c10502021674295504589de41143dc510d898e127424283e90f3a1ec2885c4b322130f0c24851078572400a2bec57d02f93b861c48ee0a20b07fc1204f4b86ca3d2a881c56502d53f460d88fd0a203014c0dc873ca1ff14441e886bca1fb0f0c0258024a1f715fc7bf50f9836e045a87bc40f009218522edc1e709ea176a87ac36b03461f3c879c0c502f943c633390ef87a2124a767c5b918c60cfc38090a520da3b3c2ea813b062a141c361853d0a560ecc7ad50ed83ba438273dc3611cf543ae23a8658a1d307940a850e786c21baa872c5070d793dbe3848f6ea1c700f403750e18b32176a86fc38b1c19437628785830836151214ec29d01dd436e24684c2a1b317bc3074e418c22183c0268e40a1af01ec25550d58d12179c32c50d386d61a0c04982aca1a30fd42038024a10b006484250cf808e0252866c5ef219710cc31750c984120bd2863c5a30b95431636485e70d5d430e1b786f6a18307940a94ecf8a0e3b3a85dc4f10bbd42e62cf84c0a16f36a46ce81831a4542ce1b7833ea1631a1c37b50ad85be42ae07082f6a1530b7c17b50a78a0e41f2852c5951c0d42862a4883aa13f11f432c509d81ca0bda84dc54b212f13f429047078e0e1b4283bc47d0cbd40e6014805c9c1b1c0c37c4dab84ca0d1a682c4cf1a09354e2f786bc9a83350481c8dab030a354a6a0cd411c1941b62dc85d8a0d7143c2c450698052017c82087d0a0cf075c1d7505b86e20e5a82bc5491e6935260c381811a91415616386a0a07f1ba41da4d9f84aa34726a0cd9f030e350281cc181030634926aec1851ab940be37f86d0a03f07f412150179f96043a1efca11140a0f7c4fb500f84ca0d02101c203040a1af2805c6bd040a0d72804c1f504853fe6310842a9fef124c24c859110313fa603b84d10f85086612681ed04313f8e09781149fb316fc2d84fd386a605d271dc0b3016238ea7e4c2951f8f07dc13d4f8189fa15aa7b6c5e50c0d3d7e24f849d1a4d3ca616983949e3f1df42124f1d9a5e04bc68a4f1b8cee19ec24847c18abe1f043934f13865a3d7a785c0b1014634b2675c4c9088e33ac2154eff8092041277ec62904913bee27e8f489df3131c7654ee78cf619c23a1c4550a3a1d0c02f4ee581a20d44770c5bb02f91d0e3a180f09d9f16e429f4ecd81a205f2765c0531fa53b1e0d88fe90eb20592759c04d00493abe38086f49d5317e435e4ea7856607bc142826c9d33135c30d84269d230d4c1c74e7d86a609ea73dc38705d20d5a73cc59f0126069a73bc9c7139a191c57e49c78c9e190c4e34e6f8b2a14aa084c0c502e9040e0848019020539a635b860e9caf14242954e518e0e0cae1958f5e88370f2421b44118822007420d4e418786104a71cc2df05e938de2c785090a5938d628485309c6701c403a83449c5b10242984e298806388e283852e9c37100c29943c58d6e1844307804d078a104a703c5070a5922462048614911b047418e488584ee) (ReplayFast.packedGroup 6 0x4a4247cc5570aa63ea447c52ed83b60ec2975c47d04754ba682a83b0a5cf0bd41068a18a5cb0b7c50392e3841a0bd2970c15b1e7d4b7e8648612a5bb056c12f8816a5b7167415552d981ae473296bc4590949481633f9204a5ab1b0433f8f4aa5a7432430a52d19ed20882967c15b0add4b3603c81a4a5970ba41c68358a5930ba41c68356a58f2d3c962ca332587083471c52c18aa63cd295fc4eb00f6129a95ec6c50d8e2d2a95dc63917ed4ae610492b78bde184a95ac02505de466a959c2ef0bea1af272bc58f1cad4ac614582fa892f0f0c24b52af8a0e14f2956c0d71c0d4aae0e38188a51b085494652a994f6495c59d52a786660eba952c5fb0d794a8e10a92a1842226da94fd19706ad4a7620584c4a53709f41ae529986b6097c32f52978d720d5a946c2f9251a181a94ac04b08294a4e03d8d90a5231b3c35382f6a51f072c09c528d87aa035c298528b8b1e1424944c04d250f012429851dba3b609f2942c2c724b93ed62cf8fb4a3b717d48ed5283809a105a940c6c50d9d49fe072883aa4fb0614254527b82b60d6a93cc01f04f949de16e835ca4eb083450852738d5a0be2938c20d14291cae16f872aa4df1b1454e526d8a922bca42ac6170c22103442a526b86de3eba934c5491301499e1048610a4cb160435e526380f20a4a930cb4324ae2a0a92fc2fb05ee1ab43028522a4bb06f41cd525b886614f292cc5490d9d495e10a8e38a4ab0f946c784a905123572929c6870c5549461b082e9070e0d62927c07b095149362a4924b81d620ea924c2df2191491e0e48396a48b0b1c154524387ca49060759238a47f01e4157523d80f20ac291dc38d0df148e68ad8522a46f0f24249523588d2010423852338d0e48ba918c1771ee548be2f28658a45b07240e28912a457071c2e648ed91da25da47bc5530aae23da841c52b0a5a0f0c84147e38b36102c3f15229818a0402913c6ff0df1489600f8280a447056c6fb522180420074082521f8a220092815c0e5205548761c686fca4371c0c37a4817902e197a90cc1611c610f461e892178786183a90ac1f70c21430e34390c2a4270a040118498a423144c012520f823a150a906c5490a9a2efa905c11b004948268138a32a40f1adc29e520587fe4362901c31d2403032c0bb51ff8d5a14828fec3891c1947ee87f8498a3f31aa432f51f781d647d60e4818ea3e7179c32f51f1824215128f7c0eb215147b601282f123d7144c35e51e9823e479e28980d4a3cb0d3c37c51e3803a089a8f0c4332371477e16c82b0a3bb0b7c86251db83ee1852200c4010989476620691d7843e18528eac0eb0cbe474e35582f6a3a3103426251cf809a0ac28e6c20905f5472e2a38549178947262a38549179123b60e388eca38f089c158518d839206228b3c1fd0501458e0628106a2b71ab417b51418a8e152456651378a92152c467510d8392173287ac59921e91ec601687b09a1f133c68744e9836613a2883c3bb2219440e287885ca1c301c48834fd989963f626acc2bd1ab1436e33e918ca0db02ec8b14ff98066456a7cdc44d2281115e22684569f0b06d48814f198b22436a780c6c321c9086601682189d8f135c7fc4ce58e0241b205fc0bf1d8d221e0188ce490ff06ec78c487d857e3c02242c4c7090921ee018916690eb167c89b48698b2621a23ecc0530fb121c61b08f8490d71c0c8e5485f8cf221f2426c6691f35210637f86f6906f12542498509078614c2386c6210e19205e354856e90171614400c6bb06b91ffe03980751bed1fc613e802309251fa636c86e50ffe1fa4420880100e201dc3f88def1016129c26d880983ce177a400c7f10b461fa4039807700e2200433e88171bde12a42b6880b07aa0f9443a91cd10d5200640087f10b461fa4039807700e238cc4078def095215b440583d507ca20248e6880690031fc4426867d0cf201c403a8801106e212242dc6d90de921063ff87f10fd221046f7880a90831b9436c88398baa02c42ec480f902e203433c880e902f1a0433e8886901701c403a887f0cfa19e4405883710f5200e0ef90e08fe31fa43f886d900ee01d46f5865d0cbe1a1c35486f51006168c7a488711bde16dc43d48038db21bd42d186811e9220246f785b710151fc603b80750cba01dc0388075051e1a7425347e98db201dc03880750fd219e4340867f10be200c32e865f0d0e1aac37b828f06de0b4c420900f102d1fa63f486d900e201d442d86830cf62034443828f05a62124039807700ea197432f86870d561bdc1a3838910711fa68e387e90d06191c3f851c780ea01c441bc21505211fa632387e890370ba418d4817871220da3ffd1c70ffe1a0433e88168fff1ffc16887ea902f205c6f5881aa38f1fac8e491c70ffd47362848e6ea3970e2c37b51c980e201d414751c78d02191c40b51c5803e006411347398e72000c0078f1ea387003c21251c1892203ba8dfc5f10cf2184278dcf1b0ce146f67e5805ea04b00fc81251bb877210a2818c285206133ee33586968e1b33ec38651b98a1e16ec29e51b78b7620628dac7010df146ce024810696e7190c31c8b729abb0f947b64d4b9a96357470b51b18b2a14b28d7c0b3015e175a8d1c645234546b6322863b0c9a305a8d5c5ef0c552f1e5e391a98c72193c4ff4bc7940618f45e351a786ba0a547c451a5a346))) (q (ReplayFast.packedGroup 6 0x38e417b8037105a1aa428185050cbe03c40f78746905b38e401b82df230e17b42f5482b88fa2b1441582df05ea08248fc83d50c26185c2f0933d0db219640ad86870ada168c37a482b88fa2b14415882d161a2c842ab86a90d5a197c17b82f504c6084c14288fd0b820e6a590c47d1e923cfc2d185c10b7e056c1cb84a5267a0dbc1ea860f0db21be2562c6cf0d462cbc32c8a738bde2996219925291fb15b42b480bb0a06410a433d31706ca4b2c964815b04be465c9a090cd257521965398b3105be49c417a48238c7e4c5c532882316420b7c17a820d1409208e98b8a6506ca4bfc9a38b81023a0b4c47e871583960e6a31fd31708720d940bf86030672219c4328a6d17da2f2c23e863f16560b7c36382f705ea084c10585eb0d52140c282865f0e160a243cc83ed095117ae7a486af1e7e06d42f580bb0e2918fe96592c902b6097c9a143d7978e0f5c98b91410c7e2b6c5668ae71ffe2bba31fc3d7178e4c5c31f914110462b145d3cf35152d2b1642c8fff152b3cd454848599e6a2a4a42bd31d0ad1208e1eb93170c7e450479a8a9487af18fc5e383d687c313f42a38ffc87af0ce40bf931707ae0f84411885717762cec604887710f229ec5e9854707ba139c28f85250b9a171c25284ff0a0203b40d784790b662c743e4485782fe13f456288572392151c7a48a630b4617048fe916d16fd215e27e83390a42460406f80ed07ba0f6458f885910ae298c5e48f491e7e169c0b28759163b1c441058e38958b13f45f08bab164e151c16f9181218a0f545ef85ef1c72290e10486129047152456288231e6a152458b83dd104b20bc28f4823958a13f42a4833923023cd41f383dd07b220944118b1d1486148479f8f4901be169c0b287591e662c4e1058710958b152479a864d16250f86975904d0a9a483499b8ba91772297c428885308fa0b7c36384fd1b1a0bdc17a8f490d5e02ec076820b036a17ac38a43d7a62e2b145d38b3317ce2edc5fd886d14ea21bc5e882df09ce11f425284a707c20f5c5d9855505ee0bd41058289102e02ec3a3906c97672f9c5e88bfb08fa129c03c8b3305be17340de8e3905ee0a2406b881702b606725d3cba717662ca49608bac97674b5c2a98b1514b62ed416f847d05ea08248fc83d50c2617bc86a8bb2a3f311f425284a90b7e0a248fc8568a5af3cd43268b14974f2c849608ba6958b2f2c5f78b2b175e2f8c5f686c708fa2b14367471582ca3f9438a504d9e6a2c8c58c8fff16692b1622992d68c7f2f1c826931722820ba41b292cb2592056c9a585a3158a3e0431f8aee958b2b3c562932d15bd3e2699e8f890c2a4c5637293068c7f2b4456383dd0c7e147c98a8aeca09b2f1c826931726a20d9496592c902b64d549a585a31f022f4c5dd84e70a8e171a9a5d23b0db24d2a9aacbd92672300479f8c12a6a7047419152eb97b22f0460983dd25d54d461b28be717f62f4423e92cb25bb4b74964534f9cf6465c1c3881aa69b13f479f534ba3b609f49a4c01b0046104a9a3c2e925fe437c43585371aa61a5a826cbc706ca0e3497f92c9209a4d1c2a49348a68f4d1c9a4c6cf0d4a1a9c28f82f507aa082430b86130db2213437b53478a9a154408e88f4a09b0d9497f92c9071a465c98b904d0db248ec37b853b109a18bc34b504d85d20f146a9904ca6872f2c5f18bed268311f440b531589f6354e3608d52a2f311f4252504da69618fc32089f6978f2f1c434c5bb10d12f1e33f8bc707fe45e49a293150c1d2f1e2cf8bc7236e4d141b2933d0cfe4134308533b87f218525e3c171268a4d1c1fc9315178d153e2a79334a66715242a6855111e92ece5d9855317d54c5635b9314978f0d9496a870302e24d149a383f926660f5498b933b178e4d048a0918115dd4d069a0851f23021ab451092e314f54d0699f82df26860bd42a38a03041a298a5e3c17106ca4b54381867f268a4d1c1fc933326760f54360861104424d040fa8f690dde13ec316851f0a9a2f1a99dc67f262e1844104934926762b9a9a4d32326920bd29a5cbb30ca6284a9a4c2df0c9e274a999d2ff2666047419b4b2f8d8e1b14597534782e24d1433f860f0c2e17d411051d18b3e19fc04791d0a68b167c33f801d011e103498251dd9686304499c91dd18254d0e16f8a2925c62a0a2a7c54b0a9e2f029a0d04904420bbc1ab533f9686151c58f533d8d7217d494d4b7b96f62e2299dce3916654ce660084fd17dd45068a08acd15ee151c5735141a67245042a98ac4a6732b242a68ade96f7154c5bd53379656153458c5335923223ec2a3890aa6670e3440d919726634c341ab4fb581623ed28bcc023003a17cc8bc532f89d613b4561532d89ce171a995c5e726531a2432d53278c9a18ec57f532595d22b4c79f8af4a647193432789bca6431934564531fa61a0d6298ec5a323f94c6e1b287030712075c98cc1a7014a0ec298bd2db081e0fec2839315a5664c4e1b2930d26230094987c16d25354bae9758c00a61b0bbc17880249df301dc77c530b8bea081a984c389075d4c1e0d080a303494c1624c84c2a6072a047948b9aa6030e247cf52ff85d20e3494f8322a5fb0ba490e838d25f70d5c42686bca5ef0e3497b52f99e6a2d0297bc6bb0df20d5c36c91daa5eb13ac2e352f388124bc61e18492a5671b0495952eb97b24bac5e052ef81ae) (q (ReplayFast.packedGroup 6 0x291c6ae922f09b61a7c5e9847505262cbc3034b83a05e0e345c18a41175329449508e38970740bc594838d06ca21a41b7838917052e569548aee97072e545c18b0124ae2d3a5c1c4fd17060b4c54e8399037a2e6c2cf8ba7974e06f427e85c10b8a3e042b4883302b6195c53b81a2974f148428f80d70c0a498c8c24b9b95b6495c5934b959e522e5a5c1c64713e52ca63218b28909b47f41c487030dee0d94980816d1cf60ba428292ff109a14dc13e86bd0036076c370810526312d0632589d2966b168c598c6870df92ca6434902f06ca29d45fd8be715ce08545948703071247f437b85a30d0e48bc523847508fa136c34f8f6d17a20a4c597c3d50b3e01e425e4b29842a0d945c88e3916664b24591c25f1e592c8616f92e314452c7616f8b13a55a0bda57ac2e9253e206a572ca45245d2b661b2801f261d2b4e047918495a3035c17b4ac582b6068254ec47d24a9241e27585cc8e2b1c544834a938a960394540d1ff05ed29fe1b78f2894f3039417d4a4588ea0b4c14980791e5a3db432b83d5148a20ca53bc079068929ce169871494d70f543034a6786ca4c1a532d00b2535291e2e581bd25d11c3e24084830e1d291626d84bc9487179432d4a39842a0bd250fcfa91195245e6fd86f8921b06840d18043020923f616f909c911f183c0268220910315545db48678c9e273a432c511085e0f4a42cc5110d7920ce16986a0817f40bc05f482f808e0692414c4eb0d41209e868860e900f0b748644801a32e18fe18783568bdb101c30945a783ea18ba1f3c2d113990f5e28786bc817f21a45e3931707ae02fc1f38ad115ba2ba457785490b4e18fc5d345a795d228e455c84eb05a618e43508a7315d90f9e98b80bf07ce2b9c27e8b01178e2b6c23e8af707ae0d942d388571581169e580847d148236340ad933d09d643541698aff14ca1a821f3cbc7017e4c5c1eb83e70b4e18fc2f6874709fa200423e88569003152442c4799a63a3e023a3c64f138117b65728ad90a9213ac8fe85a30b8d169e1f393170b4e17b43a3836508fa152427e8d8d0ad2056c2d192cb21aa200479a8a9c8e8f152479a8865152517b65678a37156e11f427582d321aa1a845398ae28bd717bc2f545a7a62e2b942a48f3510ca2a7a1f3d31706ca2b7c27e8af515a611f47a485a3264a056c99e92cb0bda1d1c4008af281e3039484d40bf978e0f5c05f80f114f60f9c59d83d91c710f9e53d83650c7e4b245cb825f1e5a0f661068a2084c710cc23840f186ca03c427e83d90b4e1e642a58807104e3cfc23e8f4902b6168c2df84a5094e147440090a914a20f9c23e8263169a0b948f9828905f1209e5348b2705be4b8c5054807a596056c79f850512011e6698b80f107b2169c27e836517b24d547a4815b0b464b2c40091dc8b4f0d946098a8b0a96248c9638505823a4bfa1ecc0f109fa0d948c0852107aa035c06f80ed0a0a1e64432880707b229a45288f3f1e9243140ad85a310022a221ecc4fd07aa201c1b2817f0672098c86288271e7e0f647a4815b00e6169c0b2875910524c5486c4829911e2c72413cbdf0bde4b7a131c4fd06ca05fc19c8b27106620d479f83d908fa3d240ad85a30b4e20040b28b4d0eb247cc1318710900f0b7416f880725c22c9a3ccc3d509fa4c5c0bf833917b2220c4408a8326aa0f647a4815b036a201c0b282dd05ea2c4c3ac450581e22a2c43292c681e34c5c21c83650c064d445f78b3317f621b453a886f17a20b7c23e84eb094a129c01a80f10d52140c282865f07da098c7c840f197f63cfc7a490c502b6168c4008bf8817f0f5c05f80f08d4f07bc388877f04d503c607887990a921a9c4178f350a3e0f5436786c5167217bc21986130c5e409423746a78a920d941c692c90c7e097c41386cf0d461a94353865b0a3e0bd434383d504121bdc36c8616904f29e45ca8f2d041a287a3ccd31714d6209c98b8a6b06ca4b2431f825f170e1e64796482796520b7c17a8799841a2832078ca7701e24c5c5f1836525fe0474486870b8aa249fa078cb3505be4b9a05fcbc707ae02fc07843eb8e161e641f540bf817e152427e843906ca219479a918107aa148406b80df01da209c414815b267a201c16e92de9053152427e8f3f0d9e3ccc95c92bc904f0f542a483650c062914413815b267a290c7994827904e20a42a48d8d07760fac3cc870b04163cca432c3650d824b2c0ad918107aa3e042d192f725f920b6192888c900f0d947c4463f86ca4d1a05fc80709fa0d9431f847d1e923cfc2d1815b267a4b2c2f68747017e200453f45ed8d461b1c362865914ca2cfa2f5c4330c5502fe27e8f3f00e6056c7a485a308fa0d940bf8339205602fc3a3882d05be1abc17a82f7061217b410980550bd520b64008b3e8e8f179c8f986af04be49da31fca670e8e299c1b292c904be4d1c5c1863f1e59201e27e836517ae201c97c8b410aa20b7c36389170d5e0bd417b85e10412035c30886d90dca4c1c98d930302b60dbc415c56b1047168c37c4807950213f41b292cb2592056c12f8d8d0ad64d1c2d18b9b05a648741478687093e1a82402c5a30a85200699e84330c5e14f48cb88008e8f4b94591463f841a281a078d31706ca05fc31f882310ce219423e80f10e060e2442b86a921621962078c47d158a155c19c882b100e201452382df0d8e) (ReplayFast.packedGroup 6 0x14441e94a9f8d7a03342a044e983e613a253ec0870345299e0ee808721e9293e28b85849493094c12e8cdc93772ac44dd82331519202e1b585f10cfa09dc3388a4902e2164c40586f306b529262f8867d04ee19d452492170921292e56082d5139929262f8867d04ee19d41b580930b3e4764869848b055e0874057802502da068a522c59901b1287e13b867d123b0dac04382d9055922f645e80be921f04842a048f782e2162246bcbdf08fa301a45ec7010b3213d4444c1dd0bbd20ee05f8799871a0cfa382c68718c519261c4833e8a0b11f4195d23318c50816382832a817f20ec32480bf0f3230348178c0f040a1aec16e86b905d22bc459e82f701ae14145f4851b8b3a14b2282c6c70a9a146c5de90c5181610cc3178541045a042c18442058c921e6405f850515e208142ce8b1c9077192405f8799205e303c41d85050c9202fc3cc902f181e3cd4102c205167920ee1748f3516791e66324902f017e1e6460c883b0a92155c5f98fa9123920ee05f902f0c921e6460c888905d220ea444c7990c9202fc282902f1832081441dcf35168d1e663cc86bb1076192405f85050b3a3ea444488f71c0e14ac07f8b3491131e6417485051f52222481783650e060e248fe85a3148a4a9a3ccc8890a0a0d9436187989113222428280bf0c9220ec4348fa905d20bc417782dd0d76167445e88f905ee2c3c5258b3711ae035c7d582f50aae072c533836f0d9e0e6c0ad86a30d4a243a45eca7d1e6a2a6a444c505040a222405f85050d8621a42ce883b0c920d942838fa90d7a29942f0815b117a23e458788d70aae072c7d586cf1e660e6c1b786a51496243e1428ae491f30b7c56848bd966e3d5448748898a0a0814282883b0c9202fc54d8f350aae287a41dc0bf0c9240bc57e85050b3a2ca4324902f017e2bf4282859d0a0e08142968b4901ae42a2324d02f11121aec17782f1107623e460985050b3a1924296852b117a2efa47cc83b11120bc417786bb0a0a167447c8a490a5a14ac07d80ff07aa293c59788bb004a15641f98a5e949f141444486bb0b3a292429680ff01f614ac47c883b05de2324989855907e62b22524ca490a0a167459488889493222441d88f905d23cd454c48f9a05e20ec4448af70d7614142ce8a8305ba292241dc88905e20bbc35d902f107614142ce8a4f0a5a14ac07d80ff153e23e459ac3f326192a7e49180250aaa0fcc5e44a4f911220ec54f8b3505d20b7417a8215149d2cd654f883b205e2a2c282859d11121aec4264a9f907622248178b0105d23cd454f4b2f842a3db241dc64310752ca616e86bb15a32b442964a7d9f5216742a985570a5a14ac46288bd81fe0fcc012483b917a20ec282888905ba1aec53e902f0a0a167444486b5017e0d9438186eb0d0a16943228a6294fb167452448bd9076222481785050b3a1ad405f83650e061bac3428645117929262f2928c9113141453e88890b3a2ca41028b1d14912ca6282850714fa16744264b218d7a2b662fc919894fb29f44448ad90a0a1b0c2ce85071c0e14ac07f919b15f718dc5794af587ee14c253ec88914d740bc57b4a4f9e6a293a522c1bd0b91222632188888f33141c3cc42059e02141c2ce86c306ca4b248b2820501fe14ac77b931292270f547b6488986ca141436185070f3220ea426c215109920ee28285071f52167481783651076222245ec5a5159920ee41d86c3109a08545458a57117e4b2497e81cb04be168c2e5839b0d3a290a444c5051f521674817883b0a0e213410a8b1d14a1213617d82f501ae1aac5358530907729045608a73119d1e661c492fb0ea91c5602690988e1f01e42544631886611a2282ca45017e18c43878be915e20d944348bfd0e2a2cf4282902b12251c5605f8b2114f918c63878a45017e0d94318930102b605c438a8799109a18c23ccd1fd0b4649643638f81166d1c5605f8a450c6229bc570884d0f322cb2318c70f148a02fc1b287150a9218c451e883b01ca22f479a8505149518c638780bf148a1c542a4836510d218c457d883b01ca247482b8505168d18c62a48889071a4b2c97f92c915ea056c189825f0d9e1a8c35286c50cb62b943438c030dfa14ec31848898a923cd454d8f33041a275a38aca6f17160d945708889165a14141698714911329bc3ccd2751c711c3e522902f017e0d945fa870f2602056c0b8879918091c3e05f902f15fa303c1b28869180a03c448f8505150e30644348c0516522e84445888916920b7c71c82f70426082c06f8f2906ee0de4597815b0e1e3632597c3651f3d2ca65d0836f072a0b3c5174a9da06a13ba522c64310d229148178c0126722a748178c1306ca2bdc2f2926125964b240ad825f15cb15ac59a865a953b2914817838d24c22bda522c6431489291e35c862a948b2ca4434902f06ca29145208a7b01e222fc2828ba8948b2e0c8178b2906ca291c5ca8b2f148a2c040789257124614145a74a4589fa0d9454e8ae5042a3cb412f92c91736167c5224ae5953a0b4c1b28adb0736167c16984fd037a2e9a522cae5148a1a1c2b485a30df92e565948b83148e13f41b2930123fa056c2d1856a965f291c81783651582085407888ef0a0a38e45884a47a05e21a41b28aef042a291c5cb8b950a0a4bfc488810b01ca152c9474a4790d230242f283650e0647f43aa85a30d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc9ebc6950ce149161b88f31072a097c92247318d860dac3984633a6da18ca9eac3cf0af612629e9c38907594f461398f72a79f1a5431553cd8d0e21aa85ac01b21694f2e372852aa793010c04a539da73a381a9e3c6811f754f1634a886aa7871a0430853c18b361024295528fa51e00929dfc6950c594ef6287904ca5fb08cc97e41d18b8607429ddc051056641ea9dcc6e50dce068a9dbc02300360d9499847899c02095c3c453b58c86268a9d9c507276304742a053af8d86163c37553ad8b1a16640bb53ab8dca1ba415653558b3a4d526b5c5071c0e14ac0258d6aa753141c42e53a7a14a16549cec04b0a554996932835ca26b19f413b835b06ae1ae4068917d0ce934fe89a939d1a7d4e9633f8616a74703140648584a74316dc8fe539f8b3a14c289ac1871a7d1c3626b870c9c1f00bc1dd84a1226a01826d9c1ad0e7d36b66d68259049e3ac26d6ce9504a63a1a6a1cd43030a06046aa4d439a86061c7074da79a5e369c0c18db29b4336840c18dac9a7f35440c08d3ea73b0614705538394564e0c517863514614e6e51789cd042a26da9ccc20d041e2bf2515c64f0c8618e451553838c8e18f460b476b80660a2c3b58ff89c0300b49c14df184ba019266ac02d00bd32ae655813702563802654cca9026e37c2654ccd5025a32a29cbc25125ad4e5600f8100a72700a403e5391966a04029c7cf691a6d4e361b481a2a71715fc88453898ac205da9c3c28705660b5a9c2c20304f51e263c482d6a707095c02e53818eca074a9bfc3bd099e109a9bec02900bd4dee2ca85dea6f301ec45f537580324dd29bbc04d004a0fec9ad5375804210525c1c02300422e0a9b9c0ad0bbd4dc601f822704424dbe340860e92f3267444f81cb12f14db60fe82409ef700f47bd536b807a04129b4cd8b084e08ae007801504554d9e283853ea6cb43bc2c492f10c254cd633c9334a6c7014c02a83089ac712346b153618b1a16dc2c2535f8b1e46da9aec11d02ad4d6e0268228a1df1adc8778588a6af1bd42dd849091771aec29f48b9a6ae22ec2a488b8a6b329d4541854b117d4d5e2ab855114d94d56286852aa6a3123c2c1534b8a2615029a3c62908dd084e1099020a687013487a533f8b762b42830c05120c14cf626783bd0849059e05d81a902cd0e0622a84a107014cde2e081af06751d0e065917c874f00ac3a1439f874e0e7c37553358be219c2996c4eb0b9546762c7919ca64b0e2c1994df1825637c298ec36f10454c6e1b98394a633100c98bc68121b14c56391805ea62717dc6d1437f85820dfa987c36506b14c263358492a6070b841a152ff8caa1a5a97ec2e706094be62ce8f96a5ef1ae418f52eb85ce0dc41824e0586c63812974c3890ea9368e33e8da2a5cf0c8c35d8540a4c7100c86c51758c52090a8b7c03122dd446626491189ab306cc6ac4125824a45d2906c70324192b960498ae491ef164c47b48038e12200a8ecc68323b1484e3359212912319fc44850db86c6436a78cc67b1e31365e2c68d96949f164c52751438d02498a7f9c0531fe5239e0d688e6a15f0aec85744bf80a6450a25ec4bf0dca12f2762c6211d8a1eca972c45125bf00bc02f52d78eea1c8c02e800704713c7e0959119088e3dac3eb8013000a3c7a958d2b107353b3e2ca8ecea58f16e42eb52c181d63dd295ec04b082548361b0930897db04740aa4bb5a41a2ed42a98beca3bf021c8ef52bb808201ba95cc04700960672954c6711e8e18ca21fc457087e340a953c11f254310dc2a0529f823e0c7a947c8f523d54a3635d831ca4ef17cc1fd860e9aeb07546ba52719fbe1c7a3e7c36903be1f3a5bec4fd0a452c5658a8b7ca4c717d410e8610a4c3069c0d180c51dfd4956012816d263d494e1328df6a46709947a2521784ca0a326cbc5b51031049e0938cbd1b2e32928ffc507233547e620484c4a3e70a141ca51dd87f6142c2984ed98a0e1f8a74dc25f08393a4e36e81a6809f03e40274d7582fa068a6b2cd651db235fc1448e9a9acb3594142828b1ae935966b282871d25472624985f31c810c6e18d9353066d466647a83d6949f05bc5274bd78be218445eb9187809a183a452c0351149223e35c81f9111d45469288332a243032c0904d73803e35ca87ac3c300492d6e5ad8b5f0a9a2d925adc54916b541b62a488dea0af482c0a84c0d981a2902826c3cf0921410e35b8614962b4cdc2a98b14a05733dc77882511d7d10fe21f8d08a04b164c28b816f2017124c2c44b15962a2c642a48b1e9fff280c50b854714513ff65018a2909ce282a7cfc8f50d79092e1258cd122423a1a7c8c2e1201d2d6e2a98b5a9f1308348104df5861a1502606cab304ca2c02222c44508ba33c252dca5f0a92296a5ebc5f10cea412430848f585d623d25e5ca631506151c53a4b9582320542568c50f15a1092e1258b9491eb0bb401248f191ea23c42ab8bae91eb15442a488f4910301548a8454f8a9e4cd44408bee8497095c1258cdc978f43445dfc51305da1af25dcc59d0a1a009407b852c976705f40d24ba9812642e25d3c11d06412e6e35d831a96fb4cfc5994b7b96f62dfc5c8854717392dee5bd854d0a922df25caceb12242339a5c1c2f31ded1ce602b8738968f012c0824b35818e37d2597c0d30d792ca65248eb104aa339a572c59f0e952b462c985829593) (q (ReplayFast.packedGroup 6 0x8243148d290c3200b4226825b00c2341438e871f1a564074675871b1a420a14753821b0caa36cc34f83c31a5a12b42494ceb816634b467584c9099a34a43148d3299d702cc696802d0c323c946758d289e4b02bc68c805100ea18a469982bf1ece1f0c68a81af1e49526e0598d2d0992132c7928d288efb02ac64480af1a3202cc696877d1a3a526ca4c82429fb73f2c7ed549b815632240598d2d015e34643be8d1d293a34a4a4d8242a93b02bc68c80ab191202cc78f8d2ca93702ac64480b31a5a02bc68c877d1a3a008c09581ab185e10dc21c94611a5e335469885c50e3a1f142d85499985e13242658d2928c234c23bec075025606ac15d824d1ece384426584cd1a4a1df46985497824604ac0908d14a0bf0acc142878920be09aaa4acc2f01a21af400f862528d20922a49c7a128d23cf47978d290c321134215549188be1c746f881371a321a7c785548f887234b478580ad1a32322469781371be13f9e6918fe71a355236056948b9a5a51ce0559472a91317dc7cf5487802208e2a42c33902fe05d2a41c1ad056e1f0aa40c075057a400aa3fc2b528fb02cc690547b9dee3acaa3cc69d0ef951de34e8d20a8eb02a47858c8928e2095c2f454738d3e3482a38c4431a5d51be1898d22a8db135c215546b9f7a346aa34c30f1a45388603a8e20a8cf347c7488d16a8cb0b0c12884470e19518e25692f0a66713240568d2ca0df15fc7be4f258a7634c2770cd151e3a41ba762c2571a3521f62248d2e8f53348c213c145033f32242258d2e8287109c68c819f0286032c7928d171a4206d40d98d311a4a1e3e3798f0b0d3a34ca213c1a9035e06b468b8d311a4a14dc6178427220a3472213c53b1dc2347c6949121028a3224697844b0246109c3bec6f31a65109e2138ec700121df2213c4d70c4207cc03a82c300aa30bc762842704a209343d490010f56348468d8fc50e4e21f417e90031e4a048c0a1878f00be34646938027035206bc0d68d171a62349406585371ed23b9477b80249e4b448468b81a9015e3462689c6210772135c2164d0386d6021c0d3490581f60422478c8f11a06111c79248f188761104689454f8a9e23c499985590aa6241285bc5510aae2fa269fcd3f216d518629a81fe9bd3399465e812f1bd125d62a48abb0a9203ac4ba5359972225ec0758ac0917322e49ac4f5f8b3e12ea6ebcf5f1bad376ea308ddb094234b2a30c4a3093a34aaa29d45318f541fe360907ea8bf4934511545d809a1062a2dc6bf066e30d2a2cc043020d501e02386c10d86501aa2bc04b020d501e1e19406a8ab15245114c438d7e0cdc6215453978a310a612c6bf065e30926b3c6bf066e3092668cecb097e004c212424f9ace09541278cd09acf3a1c12d8cdc992b50e435e489f913e264c07289509923359c64a82531921359e12a825d1acd3a162b9817899b7223c11149ed849e095466c48a9915227b40e581c7125927b64f681c5126922a645788a903922252667c0d102e9332e66d8e851996336c7428cce99b7096412d824f19b5332e1298cca896312c42b89108a8a307247d9544f88c2183a980c361260151362c9906aa89703ac17b544988064adaa23c1c50311369e6a58da6a88b100c86c86e50555510e07092909cd3100c7348e6e9c37165470d544188060aaa6dbc289050e36daa1fc38b067d3d463418f509d0b095412e825b1d09324e0e4839a991f324ca1f8c8f050a3252a1fc2870512333aa1ecfbd227d36ce68d86051a4d338e0c181ce999b1eac6d94c93992633341458ce2a79f17dc9e7543b8a1e162a42ac67f10a950e6011802105e550de33f860ea86b17bc319415581ea046c0aa51618b3610248b08890a867022c1b18683055e0ac413980b3253a0092976c36b25d950c61b1943104e64cc2a18c02502e64c7aa17c02104ee0bc40778f7302e612428ebc681081e475aa16c27706c6421c86d542b8bea0874448542986aa1af2a13c5bb0de9509605583b4a84724642758900a83f507c57354218c8618e457c4acb8c9a2b2aa0fc3e515b550769b6862ca837193c4e25079a0f210aaa0cc2111275505e35582f4a82b118c2a05413814202ac156541182e24942976c2d925d9503e83c933ca81b13ac863540b83be1762a04c2771cf52ebe38b80b119c926065d780eb1301501e2598418a80b03ac56d54038d821afc57e80eb134945ce0db9172a80302bc15853ff934203ac5f751cb97ea472c6074bbd8a9a4ffa5d8cbbd23962ec29ffc55317d1413e020904ea7fb2fac2ab8908a7f7233c10a891ea7f315242a88914a7eb26540728952a7e32fd431a8bf8a7d7228c4ca854b13414f8631c864317e12f1636093e1178a4fc42a6855127ea4fac9fbc64311614fd69f086c10d7e4fd40758e76a7eb1b049f9c643126d4fae9f986c10d7e4fac9c153f38d82190c4fe53f1978a1b0435f93830d7e4f844e680eb1276039445b86c127d6468c50153eb81ae1b84371843327d52f163238bc4a7df24840728afea7db1b8437181d5014a069a5e2c6c10d7e468c9f080d70dc21b0437186bf0c9e2bf45e280e501d6247c4d293e527d74f9c9f4c1d5034d4f9e05380a108e14f9621993e38d821afc9c153e18d821afc36193e10c8e193c5fa53e18d821afc3618a110c86285a9efc1e30bbd4f761e88492a7b70d542ee92faa7b3) (ReplayFast.packedGroup 6 0x34823bac021019e51cc6448f1d086e10e468a8349016e404c08b8ef91ed634ac39187811b3e019211ec513019e168c29f4117804210dc21c80cf1a2a0d2405b811720263b2c7b580032629045e0678f1c800f001c6968117015a322208bc1171a42033c6978f1d0f363dac391845f1be1045e7fd80078042045c21b8619019e0d24697948d19121ecc3cd8f1d08b634843a88f6b0eea3f143918d1d00be001c11e47b39a5e033c3cd8f6b1e3a116c3918df0822f033c21c81171ed61c8c6ac8c890f6634743ba8d211e3a37c26d9c4611e3a3f346934781819e007c61784cd099634cc6988efd234e0bb483793d501a91dd600f87750f011ece6ac8c89022e3dac39187511f8a1eca6acc46529151ece21c834904aa1ecc0304d1384a252ec3d9c007046d045e0678d15022e06ac68c80a919121e6e0678d15016e3c740894117819e345405b81168f03033c68a8349016e02cc05580af1a5a322468c812b0356043c7f98f6b00061c8c22e805e8eeb52fc8ba8d328eb7007ca4f470d85da479a2b3d11f0f65067e22f8d2e819f067c68c8f0b019e34cc0579476833f033c69994c90196345c0d48567033e34ac0678d330eea49c468e805500e60d2405b8021003e41ec39e8fe50f5e38843498d1f0caa1d6a2b3c0cf1a6649c430e8d1c833f033c699877524e234740658d170692134c2b38d290c421c3468c81a9033d1c360548f0b28e21c346444567819e34cc26992711a3a01540658d1700e603341a48f831a6206d43c0419f90fa4da2067c19f1a4a49c468e80550196345c03980cf019a0d240108c2f0de61af469881b50ace34ac26887818aca530483d4775a4e213a468e45678cce344a17fc3111a45067e3ba8fe5033e032c68b836f24e2347406780cd003e30bc17f8619076634a42748fd903660d2405b802103e60cf4710900502d6133c3b885611a56401c24c865504e113a612982551a420c0e0558c8885ff1dd47f2819f0196345c0d9836f24e2347406780cd016e008400f878105fe34ac3cd94c70932347c2b08db285ff00840cf80cb1a2e06cc9388d1d019a033c3c087750f263f941b780b7003e30bc27494c71a3e0cf46ac86bd02d60c0c17f85e10acd13a602a8c2f0caa1af433484e89fb3347ca6194c69a27126424985910b091e6e02a86550cd613a62748d1e8f0330bc3c08d3109a234ac7fb86bc8f0330bc29d8d291a26133c6954775833e032c68b81b324e2347402a8073019e03341a480210e4641ec3c08d310eea132429d8d288eeb008406680cf033e1c8c0658d17036601cc1a492711a3a015483d877506de007c6178d2d016602b46908c8904a21e6c69484cf1a56344c30c90051a3e19aca634d138d2e21fe33386bc8f3730bc1d9948f086d1e0661784cb09aa34b469480b3076610dca478d20833f34cc0658d17036649c468e805500e60d243c094c920f6400c3cd9001023621fc6948d131d8e349c21c92bb033d21fe0658d170366008429d8d311a5e21fc7ec85610aca34b4695843709e63dfa3c0cd330196345c0d9836f24e2347402a8073019e03341a480b70042007c61786bd0bee531c68f81f3067a1e0413886571a56532483d8fe502d6532e2b08498a993033406584d909ae34c47c18d288f0301cc1a480b70f02401c7f2904702d6135c26985611a523df469554c78502444c13e5271a8de49c2a62cd2d1e1602cc0568d191a423224095844d1be151fe00f8242a34f007c77e8667177d0d261a4947f294e0bb48d38c2f058a0af46998d1f0cd247aaa3fc34924e3007c12051a78692007c1208349234e34cc16294a6a34f0d2400f91a70502347c15e8d2504861c6c7f351a78692008400c801f185e4c34289824320b3189435e4f85a226465c1af4349816e008400c8d1d05860b0415a82bb1a6634946908d1f28fe34b405780ab1a323224a628339261a0d4c1a48d17298e469c68d86f30d2e00b41268d310b86532406785171a2a12640958d2b20b249c47c254c98c32027461786bd076634a42238d05208a34ac24d90f0a98f347415d8d1f298a008400c82c31a66007c617866923d9531668e82b51a420b0469282bb1a3e0b0c699801f185e0a0413d866905b22efc1c754c38cd21af2a60c79b0b653fde3338ff68b53322422d85bf0b5233540328d1b04aa402468e45a989961c7439387c50f7a13bc24d8f7f0ac216a2a5fc4cd1ff702cc69647d39a3206ac17e8d2100b204ac05a8d23061e3494a3e8ffa802706dc80a80532902347c38e87a10016004c3e182c1056e347469080ab1912407c30c86290fa634a27edc1b702561d4c7ed94bda95e017a3a9c1b700a6000c0048005005a043c68d87531fea40243d586190fa634a43148d33099a0b1480154bb84a20182a5cc4ef09363dfca5bc5610b5552d609b805ea9671a6c69944bf897e1092a58c6f31a4952be22d8d2ea95b170c2d8409f8876027aa55cf6b0fad52a610182808eb70a0424c83390eb5529ea348d24a94b04b469754a384b6346a3c4cc8904ba34941c982b71f7a346c016878905060a1468f81fd1e7a3cbc13e8d290c3219ac6828d2aa9434db403a8d1e9ff70e4c12e8ffb0705527e17e82408efb0afc69982b31a421c6c3be547d856e51f2a4ed36d1a3d3d9e34d8d209e4b1a7c6964db3867a05aa38dc71b19d75234644471b83de))) (q (ReplayFast.packedGroup 6 0x34bc22d813700c90456a468c891a4234bca488d211e4a1f1408b8d290a7634c46978d21022a347415a948d1912094402880b11a3206bc2e081f31a5616c42d684d902d61584699841b0d2a3df208bcd21022a347415a948d1912094408b871d0f423f8443e861f047200542144117a91a322469081151a3a094400381170242048c3d48064822f52346448d21022a34741288007185e0bf408b8d310a6e34bc225822b00c2019468d802f0eb63da4a3d8d26822f0ad4a468c8904a2135408b81af1a323c2ca3886931a2600243898778822b001c08a946f02410456617811d022a34a429c9104822b04740918d21291a322408a871d1c0251aa08ac11d02463484a468c89000e1e8469187cb084e3ef405a933d1a3634ac12b8e01022a186421591bb09ae349c69994630e3619ac68f476d805e11440304761835634623adc007024604841868d22822f187c08b473f8ae605da39ed36d1f7a0aba386c23d1a311a4e22380608cc3525c68c462b805a1886a078060897f1db4392442d885a05d2007c4c9035604b422184bf001e334225fc12d088606ac25f4567899210ec84a44af985e5184121442d8672337a1a4c247015e34640598d2d047b348c17e8313061e34547ed8d24822b402468d87250f161c7480e80070692349408a8d1506261f2c11e81ad1a31045638e901d069234948048d1b0e4a1e2c7f581b7022a08f611e82491e5e526468f8f0b206234621a4d0091a360c3c1248f2f03d6417c68f422b805a52d40308d1904ae08aa181cd15036e3b82138c5f10c2908f60288f2f231e347c68d8075057a00b47df41f3835e3fa20d8c0b31ecd05ae26c8d33016634842688d2b08c2349c017843900c21c8c3b2871d013634bc05884f31a3248dc09b85c10caa19ac0e98d1f07220e4c8578d24821b033c6988d19191204ac0858d2f02a2170445740cf816634646448d21019e347437987d3191204ac3c440cfa2ba52c2003cc2f0042001c694810d1a2e034406980cf09ae13542678d331a6234ac2bf887f0931033e0678d15069202dc0f98d3302d606c46968f0b015a3464644812b22f506c60d882711a3106c60038d2928e207cc699823d1a6206c40548c89019e34541a4805302d63fb40db94b0836306c468e82711a3202a40578c8904a23482138c1f31a6605ac0678d15069202dc0d594a51d9507ce0038d29019e34540f98d21016634b41388d191e3e0c0a138c1f3045702bc69041f3800e34a40d88d1d0c42033c68a834904a6045c0d58d19015202c464494651a5906c60868d1701a603440678d15069202dc00f8c2f036234cc82c816b04920bf47f881b7292a34920d8c1b1000e34a40678d15016e007c0f98c89088e51fc30c842b0f4e3dac12082fd21f2529a0f9c0ab28ed06c60678d151a5a02c468c81ab015a3224095823d1a62043468b80071a52033c68a8349016e3b2c39c8077088234ac693857f1ead067e90d8e9082d7043468b8021003e01d403b8d1f02d634aa0b9c66b050105ae335828102e6126208bcd8b045610b2086c10d019e345403980071a520d2405580af0166322468c8d2d02561324650410d819e34540d8834900e6014c0cf873f0f2e411c803810d1a3a045c69183011a4a0bf40b58d330de634c42b38d1f021a34740f980cf1a2a05ac69981b10692008461786ef0b6616c42b085651a56126424886550cc209c419c838f07460e7468c86eb0b8612bc6964567819e34540b58d33022e043468e83011a4a1bcc69881b1069201cc029819f0e7e1e5c01085b30ac21594695866b0931067e0678d15021a347408b83011a4a05ac69980071a5213543798d30822f34840868d1d000e34a40678d15022e13249998f0b19121f5468c416b800e34a426b810d1a3a18840678d15036201cc02983490e7a1cfc7e287ab02d63484129856682d7033c68a810d1a3a067c69183011a4a001c69484d703620d2403980530e7e1eac39e87af208e3f7c3158621016e00841d0838f06721a4c0b586550ac202ac64480b31a5a12648328d2a833f001c0cf8d288c57001c69484d7019e34540d88073069202dc17e8ff0821b056c08680cf003e1c34124410d803e0434a348240833f135c08bc0cf1a2a01cc0d880b706923fc2086c15b000e34a40678d15021a045c2648d2d1e16531405980ad1a321c746908c891fd6374c09582fd0f11045e0678d15036201cc029834920f63dac3ad8fd0821b291c31586b701a9001ea468c89022e186400382fd019e34541a4879b1a3a0c046928d230ec206ac0d8810d1a32345c1d18e91015e347c69081f304a208e47f0871d033d1d863cd8d1d291a322412a80210032033c68a8007060234941a481170c321d8417e8d230f0234841d0838f261a388468f8e9123cd1e060678d15000e348c1808d25291a322408b8619069202dc128878107463464095905d25ad1e0608b94b30c46033c68a80070602349417e80210032007c61787808f371d6c0034775848234723b0cceb019e1dd478e87608f0347b41c74775800e0bf400f82411b3d1d863b0819f833e01923b0c09b019e345405b8760822f033c68a80b7004210dc3ba8d2d08ca322478e81170136404c7e58db2822f008421b87751a5a119464480cf1a2a045c0d58f0b1a311dd60678d15047a34c43ba81ab036e346469280af28f2) (q (ReplayFast.packedGroup 6 0x34c46998d1d060652c2067c2351a4252346448251022e3472006c00b291a08d405a80cf1a5634640a18d29022a3454644810f1a3a003438e8feb1fc205ac27b81b1021a34ca0b5c41b0c32521c3eb40cf822a3454a4684d309a2033a006cd19021e347408a8d15291a32240958235016a3484006800b028634a402e816b000a349c7ad861929564e5a087c00d28d6045468a948d191204ac11a8d21001a380438e8725203a1e2c11b8d1f2062043c6924237846a3484006800b028634a479e94b2822f08d4690800b291a322408b8ec4846b003400581151a2a523464480b3015e52fc6968d191a66132c117812b1a6234743798d25060234bc0a8833f0b8a2352006c00b0136045468a948d19120bf40068d1d046a02bc68c812b09d21dda11ac00b05fa003468e809b022a3454a468c891a42094478e8776801b0bf404d81151a2a5234644800d1a3608bc6968f0b01663464690812b222e3802117c1431a52132c2668d311a6618a4257400d828634a40fa8243001a348431494b28287045468a948d0992135c26a8d2d1e16033e69980cf1a61045e0fa948d1912090c006825d1a41003605994bf1a5a34cc26486291a51002e00681431a3a002c04bd469291a32247de94a28017050c68e800d022a3454a468c890016048c0958d231a320c3c845400b822a345404b8761012e045468a81b91a6200340a18d1d0016045c3c78d20821f07bc82f4097801a050c68e800b022a3454a468c8900a23efc002802d1fe6346c17e8fbc8017045468a948d1912001c617807500ee01cc04b80030016347c6958d1700ba07f41a98fd30e3a39f48b3817d1fd619f42bc810f1a060e7c2724143822a52346448f1d001a045468a948d191201440a18391046a1c74391822f0eca34640d590110f8601cc0c6423589d25234644805d046e000c11a422f8746348a0a1c1431a4213a4006822f046a045468a81ab1a323c2c0dc8d3128f2003211bc1151a2a06ac68c8f0b291a3224a578064846b050c69081151a2a52344408c88845f045468a948d191201d403980971a3e345c8bb8776828713a400681151a2a523464480af1a3206ac3bb8d2305fa0e8408b807500e6519a08bc1151a2a02bc68c81ab291a3224028914e801b045468a948d191234940db800d1a4202bc68c812b022e050c68e4117801a348408b8d25002352346448fbd1a3600b408a8d15015e346409580b31a5a06dc028936d1a3e520480a94bc801b045ca468c89001a095c12882351a3607d468e400da91a322402881151a2a34940db800d200640647fa822f1a3a0c0411b801121f108be08b948d191208bc016946a845f045c08a8d151a4a06dca468c8900a200343e1871d000e3efca4b8d191e163ef417f8d1a82d75234644802f045d003608b8d25022a3454003807500ee000c0068d1f1a5605ac68d81f72686349c11a822f0e3a3f8411b8fbd1a3908de1808236846b523464482510ee908bea468c89000e1db402e8f0b0cc105ae08b81151a2a3494a468c8904ae05ac68e83010fd905aea508117822a345469281b7291a322400382fd022e3474117807500ee002c68f8d2b03fa08d469393431a3605ac6968f0b01663464690812b047105ae00380751a3e07f403b8d2b2686346c005800305fa045468a816b1a420bfc38e8feb21f10bfea468c8904ae11740304239821e3f2c7004235845e002c00182fd022a34540db948d191208d469080b3015e34b468c84510256405c02f4235845e01cc68b800b05fa045468a81b7291a3224003869f1e1634640958393021e40ec3a8817f0f2a10b2117c2fd022a34540db948d191201443e190030e3a1d7c7fa823502d608bc6908cad1a4d08d608a8d15036e52346448051000e34b478580b31a3234846e9839311ce345ca429010845f045468a81b7291a32240038c2f02d63484691830b0456346c016825708ba4182115c1f528f505aea468c89015e1c3208bc1151a2a34940db948d1912045c0a1c2551c21045ea468c891e3a0456a468c89022a02bc68c8117026e34ba08bc16b1a3a050c11c8117022a02bc68c948d19120144117824d1a36348c1888d25035a0b043e180751a3e3f2411a8391045508e6a4d8114846b05ac68e948d191208bc1268d1b022a08c614a82da845f05ac68e814305fa045c3c68115015e3464117833905fe34940d682c1070908be0b58d1d022e3f840a182fd0ee6347c3e28115015e34640598d2d291a32247e48d1b0846467ca4d80990586349469986f3295a34c2115c16b1a3a050c17e81170f1a04540578d1906720e1c69281ad06fd05aea378143828605ac68e4143822a02bc68c81431a5214ec69881af016634b42658d2f0b8a5234644845b235e045c028822b046210cc4fd8b1910a608ba118ca25167e0304117c22f0f8508ae08a80af1a3202cc69681431a5234bc2e2853b235e34c408b948d1912014430c85a91a5607cc118823513a9050e08b87a1022a02bc0598d2d291a3224003844709923b1c99e842b1a6634ac30c8cfb1a3e0aec39c81430e8105ae08b87a1022a02cc696948d191230bc1a48619220a14e4694949b20c5045e697948d1912045408b8d1d0e3a02bc68c80b31a5a001c617845b026e08ac9728d1b1a4e3ef40fa831728f5045e38e948d1912095408a80af1a3202cc696948d1912) (ReplayFast.packedGroup 6 0xbfa72dc2e12139396672d8e590d363a0272dc69f0d32396a745cf031dd21a747824dd383921722333c36b06c6143c37486e30dba16eca1391b71ba6160c3a686671d161512746c1cb038a25a240cc50f0b762062745c6230d2d3a2616082bd1d59388619b88529c23362c7034819903238063a6853e9bd343c42c14dd38a1e46dc66786bc9b6725dc0758b8a9097143c2dd942726be212c3a6854521ba1a5491b4b67955e2d9c5b7896b249a2dd2565c2dd01ae0bdc3218aca8e9f1dec1a090930e9e40126cfc1750b11362e07a80fd0049338e0d48ce2921317dc4844cff8fda33fa268c2ed09a11c8606187209ab30d8c89a4d3380ea4eea698c36923bd34be2678fd49a2711746894a478e12291a188c4f70621027e264809e95eb166c57a4d2d827a3dea695c5f7277d34a609e8fce9a4f00a403041678302059a2edc5970bb5212e2c7884a832306442d848b58cf222d2692c507274d348e36191fe887710ec8c54d2186ca495268fc1371f8534762cb90ba9a370bac95245db8e12176a68cc0491f59345e08081030096395a68ac287272509ee0fb80c30092009413d8f87069e08ba689c02d04b6018239fc0c5032e1cfa683c57f093133f63358f86889f16bc3e2875e84633e6c1188cfd08aa113c6834cfd9e42116c67e423184623c8a684c0ff01ee2b6225dc5970cfe13c41ff84ba874f13f48c083a70ad134062dd858f237248dc4254cff99c202fa675c591236d33863418f4a99bf496c34b4cd183b60ed2364c6c925f91f2e1c58325023a1f2a656c243201217d4308475b86d21d6a655c0fd080a14ba650d01f06ad32262ee8540840f08fc1034c2f8b2e03625ffd2cb05d20e349014bc382c215aa5d4c5991f412e4e27e90970ad62b1606b8ac4963317bc4484b0188664aba523c599281517562ca85d486971a0c1a549fd8d8244c24e5d02f1602193c4e5423184623c9a4f6c0eb0a492636075818892ff164433f848907f2130a4a5c07b0525242634a8ca70cee19f47a348f3819a0bca478c2b1054e0d8c14048e78b3614aa44fc5410186243a440c279040d21fe17082f890fb0d940b8929a90a710f418f412b9c8e37cc0958cdc878f141c703852b009610541e383c10a82464478047ed8cf63d2a3eac3890ef91f4e1b786fc8f974a3483e42718cf209c23d9c5bb23f910b63aa867106de10b23d7c70306c24f4a3d5c5bb22051ea6343869d218e1bf23d3c5bb0a1e21ca3cdc32507162e9c7dc82428f2b132478f478f8356073a3c4c0e101ca25c23c0c3ff27491df638183ad875e02bc1d643e39a02127c67f43df87be0f8c1ee89fc8ef30a2c1438e8c87c70f8c1ef4777913e1ddc07180eb11991dde48480e115c51dd62628591093212f23b0c70921cd1d6e19290668ea70e3c37c43a7893a171a05dc0bb074d1d4634984c922651ce60d1804303411c6e024804503491c4e132932a8e1b032490f466184ee50bc40592308bdb042483545b1818a05da2d6c67522160aba005d1ad001516a633d91388af300fc03744e98cfa09dc1b182ae89cb27b4670825b1d1513469288e7b070e032c80f8322899b102c8c144af8bde17b2162c2c50c9e2862228c5071c0e4ecc29580fd01ea10d447a919a885b097c1a042c5858a318a214c1c5072d109e1b581a088471a0c15382b10dd20d8c90984c086ff1314260834987861262196c5d7062f06f41cb431183c6175a185c4db0bad0c0e8cb83228603454c1ab42c5858a193c34b8a190c9e193436685b9060213dc4fc43018e0243b476786a50bae078c054826311e62eb44bf82ff81c61482162c6c50d8e1a5459c8bff0b720cfc86f836f17260e5436282d514390aee010801d02010ad607180e512990a5e14b898d01c22b7214bc0e301ca252a148ca8309d629a211ed3f927f908e62788f62846f0d841d742359e361262118c8f108a23422117c5fd10b106c66558de882d7141c9e0414380f60a4208ac3fd22bd043e3408614819f46fc9b2409d8cfa09dc33a40978d062ea2009c4cb03761f0a008c3690761003636d8e92801746845e14007800e0bf404b8d1d022a34540058fbd1a361df4a4e4007812e347408a8d15291a32240678d190256002c00380111a420acc15b800d1a3e349469481fd089a37c4087871d1d12345a008c0971a3a002c08a8d15002634940088d1f0efa3f9a008c0131a4a025c68e8011022a3454a468c89019e3464095800703fa043c68b8ea3004e00b468d82950441004e0598d2d012e347400881151a2a523464480cf1a3204ac005809d01320b143a98d3300ba1c74009913a821f0d4c7e98e7d02fa164c68140979a46045468a948d1912033c68c812b012e346c016800b0582349415a8d2107420aec68f8011000e0b6c14b810f05fa3a8c68b83531fa6045e888817c821f0544196410d8da20cba04bc00b0582349415a8d2107420aec1188d1e8023002ca468c890022347415a82c1057609346908d251a3e346c69183a1046100460678d1900160274a468c89012e349415b947d1a4234b411e8010819f002c0578d21056e34941598d1f057234cc15a8d1d013a523464480cf29261c72067c0af1a420034694800b056e349415a8d1d28ea3f9a006c00b056e34941598d1f057234cc15a8d1d28d23cf2005c115291a322400580cf001a3c2c26584cd045e)))) (q (q (ReplayFast.packedGroup 6 0x58409186e90dc60a0c2838e0701ea14ac0bd82b506de0d1c5c18d8b1a3207fc1c185411ad634b47188e191c3a32c42a98219097e33521c1c6e30a0e0d9c09c86e91c0e14ac1b5836f068e0d8c5c18d8b01ea03f48a18abd070618dc55f843315950e0e8cd8637157d0d1e07e850727663c0c1e086b91d46362a15ac5070dd204e4295836b1c0e03d407e83670dc60ad45478f030fbe190c55e42b59dd2044a14bc1c90b46170437c9097156e4ea41c7413982263c2c333836701720d8c09c88c1118e2324a2888c282730d8c7858297155a155c1b5836715463a343338aab01721b3c09c909b12c61b140858aa9214e2ac214bc1131e16199c1b380b9052e2aec57481c51f650a5e089866706ce02e42ab8269157248ac34f8c9284d3071c7d941298a92425a089cf0b06d60d9c1b186e90dc6250c4a0894d0226155c2a98549112e25144a48e0701ea0aaca2083f3129e362c2838cab0c6e254468d907d1a4624fc08582dd0d8e0dc4183411386d6249c08986530c8225141a389c682273cd449f40e788ea037634a8ca68173259c785866706d6039c49586cb06c60d9c06e914102f202e40f482b502260a5c70b81c70392230a089c6cb06d60d9c4a1889703962a9a05cc36306d6199c13480dd02f23c2c365896701ce450406b811d017206f40a880a11a960e0a05cc269023a0d8c1b5866702f23c2c365896701ce4504495812909be038c90c81610246385c6f1814d0172044c65a8f6b00561c8c8c9865300bd137e073836b070719344a240e3958e194c4e140dd81ba09a44b380e70a05037607380dd04d2038c45389c70c822f1c46640e381c60e0a15acadf056a232206ec26912ce3c2c07380dd09be27143208af3178e271a26fc5490e8d0376134896701ce137c06e85039382271c3208bc715c5137e134866701ce270c4e38641178e2bb206ec0dd0707039c1b5892704d2271c3208347978e254206ec269023a199c1b5892b02520d8c07480dd02c2048c21c817900da378c65a91bd022509a607381290c9e26e20e0c8f5004a17fc78040e781ae1ba4703898f1e160d9c4ac81290d9625cc58680e716f62f1c4f586411719039e49589591e16199c1b3836b131e25cc5c48b8712e2039c06d838303821b740b0930306de208c2b641c18a060d9c1b5897102c2210c42282e106c611d42b184df171e1204981834704d2172438881c12901137e14e91be87070d9c4ac836b0f1225cc4758129161a04744958667170e25c47858b89131e0b841b186e30dba1abc5df899302f60584421884505c24c0c1a3836f057a208c2e385c90382061c1c187910f263fd483d87d909be131c69a8b8109663782357c5e10d5e17bc3628b8c93271b9c30749758bc22aba4b9c3670cce0dac4ac80eb12e613f47858975131e1b9c4c982090c2e0f5428f4993a04224aa4c7c95906d60d9c4c7851901d636cc325892c931f263c4b3c0d712cd263e1b389591716192c4f549599256035c78586670dd2381c4ac80eb131e264c6c8816117ca192c506499397d2192c507498f92b203ac78586e901ae263c703812917c6264c5954be39256199c37480d71c0e40844ac80eb192636440b082591419264e7858a0f178e19045f54991839244aa4acc36b0dd2035c4c78e0702522f8c4ac8931132219044c9499186d62f1c325899097c73c2c1b58be30c9e24d25d6c1cb175a3eaa5f1c549131e04a41b5864f12524a0449c93f3178f1b8c373914321b217bc5e3498f931e03ac5f14e658bde043a5f1c64d06d6193c497498f8dd2035c703836b131e19344be4bada63a17224c7c6670dd2035c703898f0c9a2eb24c7c92b1cca1ba406b8e0712563c2c333836b1ec63d9c5f18161131d3d9e78586e901ae381c1b5898101d6194c49a4f639e160dac333892b0dba4c0c1b78f6301d6265c415c4fd10553d8e78586e901ae381c1b589810ca6283a732c1611b23324c8108df7058e082412f8b53854e01e46c84aaf87aa043a553c3371cc9259e3748e069257035c3748e071255258e1b1864d154924ae1b1892b12c6190c557496386c624ac1b589411e162ab44b386e906ce258c88684eb09da18e45538aa5240a2ac2495c36306d62d4c075864f12552d4e1b1864f13bd259e374836706c60dac4b18f0b01ae381c7b18b6512ce072489589de82533c2c1b5836302522d4c79a8f638a9225a40758aac96a71ba41b1836b0252035c5a98e0712cd2d4e374836706c60dac094896301ae3c2c7038b6503920bf41b183670dba2d4c374836706c60dac09489630b963cf634f839a96a7168c3a9496381ae258c55180eb1c0e2d4a094c36706d63c2c0948f3d12ea3cd27adc3d50412043a79ec12901ae1ba41b38e071e4f193c4f54f2587fe09c2094c6c70d9e0dc417386c720520c1418381290c721d3a481cab3120625ba791c4750ce53c8616a893a9e3f05845f380eb15dd0a5e0b082969e3b190c8d24f0b8dd22eba781cbbf1e02040478188f49e0b10dc89e4f0387824eca77ec3311b393be60b0898c904f450c4134ee982c21dea481c0eb16d50a5e14b890301d6231a770c49f098e1c62765c16101c20622763c36f26053b1676293f501c603845734ec59216228c07588ce9d4707fc9a94e9380f20b1c1534e9186e21dea740c3dd09ce151c29285cd030e12aa17fc0e122b6) (q (ReplayFast.packedGroup 6 0x1ae435d91050c5d2a6680f881a952f0ffca1b4a8f8d824acc8f64a3b8bea07d43084a379476152451b4a8d951a06140c18db0951b001c0c08d5a93bf05846fb49939e3a468c8d286471405263e03d800691b7067405f817c9187105c209867f227d15e601f81f520fe090480485790c4e236c1e0928e8af307d401f824120fe259c46181f5048204742bc49738d020ab24b8c07100ee351a4b6c6bd12d715ec82641f38b8607ca4b4c36306ad259e2a0913d0d7625024b2c4c7093e13bc81a8080924b0b54169892492c7165429949598a1a14c24a1c3e50955250642c928e927f362c297492b82fe45f246ec51711b9240e83e85112421237628a802491b700fc11385ef26e1230e80488c303ea236c312937091b7237401f88db2011237680488c303ea189c9b842398d0608e2461c03f201207d446e803f03ea3ef4461907f04572efc11548dd8bde089a461c2ed1185236e0fa91ab044d232672c8e8b07263bbc34c8ef2918f26dc16989f29187434411348c1a366515c30a489b808a089a0f1c1e30169225e33e85ff04ea19c2422c12f2145210e0978e82905704bc726482386c609dc80d435f81d60bea180c30106bd1f660398ee283e7131c0f990728f270d4466747918bfa17fc6c547458d861d123c4c54d0a92297a3a3c0f303391abe287853e8ccf36dc0034117822e067202ec02b02620172325c0750566400a2b1c9d513b615244e945038e060e2400844df8afa0424742852c868f1ae4316429781261a0c9824129a7821adc448411381720dac09482970226269c15ac63d12750a5e78580b902520a5c1b182b516e21ba4960850317dd0ad605c866702520a5c1b1834709be0a5c1b182b502c202e409489e7068e03ac28c8f0b06d60bec104821116ce13f4373852307aa185a15ac297068e0ad40e4898c89bf4b045b64347856a072478580b906d604a414b811306c60d9c37486e309be158c1a381e911d20cdc0708da905ee141c16e82df1616214c08f810100960aaa1a3c363025202e428382b5052e0dac37486e31c0e14ac32582df16160d1c329c36f248d192e3748b13052d158e37482970a070b8458944df856a072405c81292256285a25fc0e128a10ad615a866706ce1b7405c86d1172d0ad61b380b90252044c5d182b50c6a2e8215ac6e906ce02e408982b502522e445d194410c762dfa15ac6dd0da20d9c05c82831ec20a5c1b5897b02c24c0c1b786dd10550a5e0948f0b0cce0dac05c836306ce0a5c15a437f8dd21b9c1bf42b59566254c577816115822bdc0e485cb09da13ac5668adb0b4a3e04573429786ce3c2c2d186dd01722bdc37c836f06d6254c9238ac0822702e478583670dba044c094829715ee2b040e482b50b461be41b7839906ce292a15ac0b902520d8c14b81130cce0d9c7858ab315de05845608af703921ba47c08ae7255a3eca14bc0b90cce04a408983670dba0a0c14b8f61172e0b840b082b517220d0c1b7882a870713f40b08f810a4217047d942b586ce02e40948283052e3d840898667172e058417086e90dba1b9c1a1836f0df21bdc2d186950ada2e9423a847d170a169404584c316fe10243228ba0852f0a5c78580b90252044c1b18f7516e207241cd82d513cd0a5e78580b906d6199c094811306c61ba406b80eb052e259c4818f1f1b210a5e7038bee82271b741b1836b0172044c14b82b50da225bc5e389a52832408215ac36b017204a44c2865112750a5e368895282271b741b3836306d602e4089812912de25841b88f21072904a636e86d082271b444bd40e38a0e14ac7ac93b28173038c08980b91ee9044e09483631e16044c37482970c9a2d7a14bd4410c862dba094c0e306c63c2c089836b12d202e4373812916c908661ff88b482530bec920925f04120f5430b8b6e82270d8c07180b902264a442a4812921522c22094c363022602e407192910a9204a45b4864113bd04a61b181130172038c1b58f0b252215245ad86cb178e277c3258b6682270d8c05c80e30dc61ba41b3811302524a4209cc5071c0e4ecc6c583c10a5504a628385570aa6381c29588db16a251041f98b551b1618dc47c8b571a362c0a089c50706c60dac07180b90dd21b8c08992910aae154c703852b11362594a2083f312d6362c31b88f912da346c4aa411381c602e494881c902260b1c1cd41138dd20d8c1b585570aa604a40e48113248d04a6283852b1c0e012c46e81012882030c471863720fa2392089c36f0a0e1ba42958e0706d602e43718347031e01e407a83630dc62e0c68c8d8b04060a9a071c0b91e16199c1b5836306ce1ba437181130272038c5568aa3155607240948aa90a0e381c07a852b0432154c55283f31b160e6c0c78d1904063a4a10cc1c9072e0dbc1a38f351519038e3338f0b06ce044c09c80e3157608645748adf09fa05842b58e910b462a64990920f08662bcc32089c484333c2c0718367157604e41b586e90dc6141c70380f50a5603f410c82971e062a64173902913890a5e3ef8ad915f62bc210cc36f06e20d1c54c40e38272044c33383670dd21b8c10c8ab903920a5c07185070a56381ca2083f315d6362c31b8aed072e346c1b88a96852f199c10c80b921422b7210cc13902260d9c05c83630dba05847d981c9052e08647c08ab684330d8c05c81130272199c1b58fb30392) (ReplayFast.packedGroup 6 0x1a9636085ef08662efc88d823f21a24adc9b8846e858b1b3c2e386a50ad60b12710c5bb0b1e4372578c513254d215633f8854817302e4857480595e2388205cc3190d8217bc5df80b90a0e346c40283fb214520162f792b70c1e4f1c4024a01881250da05cca010c9a193c4fb80b9214e27ea05cc64d0c9e27dc05c870b21d5429e1ea85490a3e1a9492c40b9823a0c6419f943f0b720e3405c853f175e1b941e240b98b721c04360867f185e13d405c90ed06d9280618c85ef116a4adc30794370db21b943408fbb09261d5c326864f140227dc4fc89f5135a13f423e85690b46437c37c8a7f214d1d5e2dd8756a23f0824863509b8b3a19fc71693a501ee426a888c5991f2f1c247cb510b8d023dba881d44f2235284e31c8a12845708ac9a950f981922d1a875c64d1155429e32690a6939318e44e450bb804642ea863c6130c2e1adc9e550178c9e18e480b8a249aeb02fc6ba48278d02209a459c639116527c631c89f0a177008400e8fbb0d02422a833c63920ce2892857c64d23512016360860f0dca2012853c64f13d1428e2f7840f1ff53e960598fa4a14328d456190d71289426e93b86c10c1e1adc40250958d8217c45df508ba1a21f7c30750878d8217c45df88270d7a4ef45eb50838806418a4bcc11d08e602c40a8491592f207140e48914a0e7030c080804920bd419e4e48939249a284a832c8f51e01418e93b860f0d6e17d449f505f8c2e184420787de911f1ae444748558c2e0fe442a488f911e184282ec5f31e0940ee2bc846e982b1a1c8754bdb97b6305281ac0eb0a4140c67ce8bbea0530fcc5dc4ca185d2328280cc58d0dd532866509352a02f15245094a23a02e288a2a2c5070a89405e3208c0a8c6f08f43208637216e22c22f6c58f0bd92b46568874d28750c0e1748387017e0c0a809c047034d0c0e9288e7b24020c0a808c1611e7d40169ce80249ff71b0c2868f9e9fef1014239803d0a653fce02182b09fe3044c1574feda73a420a7f4c59b1fce14b429583f71b153f9e2cd850b0a1a362c20585329fab17ec35b85f91b1614b244dc2a911360ab2313c6b70c4e1512402cd190a610c6632183188ed30c943b443198d964e0c365899306322012785c11f12cd0c66219833f0b72481c2a183190c5d3a4e38084f727bd08de1c38236900b20147ea49e5871a2b7a446c23f0c5d201632786cb100a2234785899313ca39dc45882e10aae437c2d192f5213a3a4a785cfe7111a1b2c19281d7132601b49ae4ee387163c2a446c64f1fce1b2c4c98a2b1cee27bc44688b10aae072c54989071d2728442d28a08911b193c2198fa9023a284489e90a10c5e035c11f890303aa01ac0a848059fce1b2c4028387132628ac2198703279e3a4a402cfe706ca193c365888d132628ac19b8fe9071a4b2c56f815b14361b3c352811d086620142b5488d8c9e27bc44688b10aae072c7714fe98a923f645084fe79faa193c7f3893692d3097c4b44fe78c9e1b2c73b8a2b132649345088fd91162155ca214fdb8aae36027ecc43327653f563278a229fa3193c49b4fcd8c9e28427e5c51116413f1627590d69f874c347804fad87aa452a4bed26912f93eae1b58fa18126167c0d14f9b8e12077c0084d918b3e36427c1d20106453dee1c4836121be21ac9ed8e7a94bb29742c78a3514ba142447c4f678d864be27b1c3d51ec3035c7114f1f84ca290a78ec2f1121d3c2e192877c9e131a5c37b4f078cf61d12781c3d51c4539162838b2088a31b0c22880e29bcb4e8c68b4d85a5f61bda6c0c1c91e7a4432654c6950df932766548c9d1c8a04bc6f24c9d995232da64dcf031936127c24e8d8099373c1c2518d8487c70f8c64e849d0946326a781cd871e2212847844ef3814e177a771c39b0d3e1732757cb8308291d3e1b5874e9d47421c15443b3876610da749d2ed017d3a362ee817705e24bea444c0b30b322222745c36f07293a0e0ad918c9cb3165c5d7488d85d20e344464e4d9c7242a471ac20901ae38c655c92851cf138660e489069c2f08541af48898e0222226f1c6230a8937863418f708fa71a1c3e94db78b76437a6d9c59f011235d25adcb5b16c1368e29a93849b230dac0498ae5034a11d49674d5b8bee4aa26a5c67b27ad339681789928e9f1a0c04982ae860f0b9c1b886c725d63cd418385510e9d334616c8cd099ab13ac7884ccf80f20672484d3cf1a563dfc48446778bee1a5433b4aab86c62aaa65ac6b90de619c2658c277252e027264cc40f21ee14c25f1c095219e01141384bc78d7623da46ec8dd26a200925c7c4dd0d792e3617881009717163467246af8b761aba5c4c69526252e1e2db8eae97031a5437a484b8b1e212a5b7c591091a19ec43985871e9e145c0ba476987161da25b4c25f051d2d9e33e86ea96bf16345d74b5782da1d1a5aac6f90dea0dbc34383410d56196a42dc5f70d2a216c3384b51861e4db2586c3f711cd2c0e1a9817887c70f8c64c4afb8e061baa579c6c30b2a0362578c38b06452bb62d086ea95d7163c71a4ae9a05e0cda56fc36522912b2e2648424957f15842484abb86e247cc7984ab986d6024c55bc68305612ac638086f694fb076c53e4aad84f20d72417c04b105d2aae33e8277110a0d6c35a86b90dd61bbc6d14aa98a123ce2553c6bd06aa4e123eac3610fa92a963228bc09547))) (q (ReplayFast.packedGroup 6 0xc1c27b801684170d7c4c09240802f193c31c8253060e005c4e5820b15c628dc18289490a922532182c9c50a922b3c95f91e108fa2b72105c0170217193c05c8f351371005e327825306620fb449880b9060e136c31c864f13a60b7c3668643087242a471c80d701c200dc06d820926c6042c5f580c114e22fdc5e7820b257e435c23d8016821702e4183864f13a61b343cf913f256e12bc36c86e707ea1184233911b045a465c182830901660dbc08580b126620ec40a888df06e223aa3cfc643060e2f345378bf317d2478495f847d17c90fb6198864f01723cd44e943318c9e18e426d830701720cc42a483ed12b6261c4cf899d05be478417b89970a3a45e21f6c0eb21521b2c2b14331a4960cc431c80b91e6a20944af43318c8602e41984017802e1e7c1f64a9b85be447c17a4a95822a42a24f8d0a901ae388c1ea8a9484a70c1c27b825306ce0c1c05c86cb13e21a0485390dd2106510419986db1f4927c61298367060e1b2c59686c30a0e27c4a5493830e06141c1b384330a8202cc7d280a7275635aa4f8c703071202c44aec0b30761045606b81149167193c32194551f9920167e6945f1fa10cc679a895c84a72a6c7678a9b060e16943658a9b060e02e455191430d024c64841824513e20cc40f488050166391c7298253116618e45128fdb12712a8e54d80b9154618e43218af91816268c5a28b9f2152491c06b836f1c0e2c3e36d8f0895471b2c54d83070172190c5878507086634042a080b12402029c056846f080a2a8c08d80c31b020cc42ab8d3f13352a8e3618aa31a45360608d80c3066234fc44e4b3d89e22cb490290dc965b193c32186cb0172257473b8a1123de3f4254dca9b09ee0c1a54dc0b9060e2a6c8a186810482193c83385ef22052a6e36580b91cee2c3c32786430ac63f448f78fcc92bb2cf45968a9b249a2572587c0b90c861b3c3638b3d161e36044ae50a7a286428e12090cca14305640618156868f1aec8828346a1371b1c3628b44a0c71ad45514dab85ce36aa595c6c724dd235646a855116553f0e91b946308dd2b8e9368ae29f2f16747d48f8f8866141c44f8e069eab143c52791f09e6f14444874b1b8866143c5519235163641f26f4c0490049169e2d38f3696831b0c2838433195641f45518b1b82362c82582c0b916822cb2183c307215d2b1e204909a9587046c82e4a918b1a37a252cc0a70561260e31c898290cf02e431c8b1a860f219c7c780b90c9a0c1c2f7868124ee4f0c1048a9114b238e49914a918bde475c7e14a618d86297e2ca8f6e94bb028c1564a59952240845824a3586661f52433ca5910ce0c1c51a859d0c9a141c7d488f9118a3d549904a35946a29667678306946b19341838ce5162a219c5618a5d14b228d45308a5f08fa38e44c087cc958719341838ce5162a3e5c1048e3913964c845618945257e340423e8ac69f2f339458a92b7227e0f543728b1d26424cbc85048678c9a219a722c5ed1c6d2ed6341874496b716dc3c991b4962b17bc5004ab58d863912222c44519ea11347864a95936a24dc86b8a08860f3e3c2f78307264619349e182090172193c4abce39139d0c1e183864d0c9e27da461c6c10cfe30ba183ca951f1e230c32689570172186432789f90d962c545bd80bf060e2d6a54ad323104a3e3a4abc6cb0172418c4ab9141146a2ad44bed0b31e51255e05c906312ae082495b913f07aa1b949208baf12f920964128f329303082485148c39f1e1b2c461854d1302219c5da914113f316645d749818a9a152499180b912ae082495b913f07aa1b9491c8baf1301230e32688c301722a52461d0a70c9a3e3c05c864f218e272436085991f2e19fc95b88c307aa4e848c089f8a18f02fc4e485ef0d824adc89f83d50cfe4d247c6851f05e64562853c64d1f1e02e4831ca9520c62096104882521470f5495b48c38d824adc5c188c3257a011c3e744139706104a843c103000d176e2dc85da976b49245da48678172219a5dad2b7227e1b6437283d506d2153491c80d7260e056c8398bb514b541ce5d480a70f9d2ed63658bb5017e494c5ad495786be38e44ab50639e6a255c0759273206940ee23e924e9f1f1b2c4c94de98d6e16dc6f48b869ecb0dac4fe4f3d87f250da152d03b223508e634086c107fe30bc152823893930824799492785b2079c1b383b0922f011402481a68f0f024c3c34915804a0b163ef8858817302e4162879a900b22a432089148f37193c4e442c5a1460b1218cc64f124d0b1699180b986321b0436580b9058a141c2018e292882431c7c786e50b3a3da435c85ef20c641cc1218804858b429c05c831921d6101c1fa83ff11ea1e6c8989135063202e487583ff080e0fd447a879b214e44c4162479b8cf2421a162d0a7202e1e6c4f880b9023a4a4406b82c506de0e5c0de806d02a10b1618c80b921d6429c3cd89f1202e4a4406b8f330412245c2d187ab023a101c1fa88f51eca1adc3ef913d01aa118c0ad8151058a06f479e4f658c221b647844917823a483c7b284630c22054436c81bd122d43ae8538319116a44c48759135a14e405c3278a1324fe22ca875c319116a429c87591318d2e318a875d0eb0412429c80b8f32a1d7429c08e83190c263d942dc901721d527c632789f0a1d702e4977897980da25e286ec64f20cd429e05c90a38632) (q (ReplayFast.packedGroup 6 0x36d65ba9155150d368635b85fd082a14c26cfcfc70ce9364e8e083c301dd364624886749b0348dc7aa4d4394ea2f4403d89949a47350c6d0800699630dc45294c0b97ea152c6074bf397e623ba339c6710ce617f42484bf78a2614dc81186f897e723a41b888d88d2700b43494beb8cce36d25a2c63916892fa62dd88190db61d4a5edc58f10312e7e5cf8bdb039626825edc8ef173e25ea5ebcbc9175611f45dd4bcf80f60a3a5e6cef50a3a371a5e5c5f71dce3d1c3164bbd9e5223ba5cccb9911452ec65ba8265150d2ea60b885930a2a123c2c44a2797f6289c5b54b5b97622ef48e54acf9e562b3a41bc8eb0b1e2d6c41b8d9e973f071c0e28b9c973324640e488ee954719345514b5b8042163c2478d9e8edf122c3b74b4b981e247c2a58bf48c4f189c58d4b418bee3c6a59fc3cb0a812cf629c831e9673122c0774b2d85120a42592c43520c5243e7be890f0042126222bca37146510fe21f845722992c762fb8b1ba3d63f2c0124af59bb6375c6ea4ae38bee3c0256ec021082d2b6629586e50c2915662ac88b70aa622ba2acc5590aaa28a2567cbab09d62f02551c645123d2a6e75f812f1be52a5635c8670950b012c20b4a7d894641a2538c2951f0d29b60158029000d169e35b85a694b7102427c4a4d8cfe1d1251bca0b08fa2882516c2650cb5289e1328a7490131c0c27b8808942b3c3c30f8ec29427090c18f4a0989da48aa503c59313f928163ef906493e310242cd867f23ba4c1405384991f29266e284899b078616224f5cea915b23e7a4ecd4a90e9d12263ab91b7091205bc01249d59572434c43a809703ee01341e193431a4248924e9c49d0946364a4e8c3d5249d22468b0889101ea03f43ef49c781ae355a4e2c4030c2a1adc29749c18b2605c48774959a2c21024a15821f12b1042e84b918101ae042a4dfc591103126e699f923723711a9e6f5922f1b1e0afc353499f86e2409a07dc0fb06c6267c6c54805900a1af24d9d42b1fce4f024d8c363133d26ae2048aea933f0bbc139899d8b620d724cdc5092015265e0248224930f084471c49818bde3c024bbc0af157125c614082ae92c74584448895f81fe03dc3ef495b90ea43d404b48eda372106c3ab489d913a48b44768b98929b17bc82e494986ce29f249ac7091751149e29390f8925b0d8c658492980424092492c5f31e7923e6039897091d7142c57a48df86a64f6a46ac0511f7d0e0601a83808ea3111c3a843df89360f7a05dc135017510860d7842091a719f4a1641d1835e0742453c67917ad1e263c48bca913b25dc44e81cb13351e2652d87890aa629b2412c01d0122012c98245ed892617b2402c6bb16b64d823cfc04b08311c5e0ee81a08bd710cc283890e8ac71af477b852725790c6601084351e6d0c1e2198507113e388a182c0a92849082e1c48f0882170f546c84017841618e4327810b0172276400b864f060a042c05c86cb13a626e42b18824802f0c141838319002d0c16085864f0c8602e44eb42538b2a3e3a085c253002e167408580b9060e3e5c58e942084a7042c79a820b1165042e0858307288a094a085c30704a64814327820b0d8202e40858f35219a10cc2f590a720c61a1c05f82410036007c0fa92b716420f5428787170a922854502830514191c5e50389b3144e278c9198a1884a70c1c31c864f041602e43cd82530e2d082e00b859904160c1a38bc6c7202e1b3a366c6d90dba0aa218cc59d2881082e27b8716802f082c00b879a828f16e419f83a30bad005e105810b002e0c1c3658e770bde0c6436085951c36051c7fb93908633082c18c80b90d9a193c4dc89c1114e154479a46cd860e082c3658e77240a272c36080170172193c4df90a70c622c6c4d583d52076270a23dc6390c9e24e2198c6392769082e105830701721b2c31c864f0662094c9c143318416042c183859501723e3c085864f060e082c3218595002e02e40a389d7145a24dc85488f9152a035c27d85091412258c50d83d508fa49f479f41478b2a39a470d84030db211cc0a385de8417082c3278a130c9e18e405c893923de2762105c3310c9e082c23d893111fa225223dc2df289642b44564331866217bc08580170c9e082c71c8209227e4adc9e186d90dca0f541f685df037a11ec920892d124a0e6a23dc9b122da27aa105c3310c9e02e4494820b13a50fb6384902c866302e43278643142224dc8f789d682170cc43cd8307021651144e383318216193c31c830701720cc41298a2b06630cc4183810b24c61b94a208306866302e4183810b0c86193c49b89d705be42ac5a088b0860b11f43e6410b860a042c182864f138a15244e04305a1ba0cc4183920506090cc686e83050c9e005c18380b906620b7c79a8631214e0f541f68a0f289624d21f6c549126226c47e28a0486631b2c4ea89d11252158c4e984eb0b8e40d42d184fb24b50c2646a85490aae234a182c64f0c862012129c4031536276200bc0171d9e0c243cd8309002e094c18380b90c720cc4201816b1cae2a6c4af8b3f164a29345a5830516710cc631c8643060e02e43658b451816268c5428a9521523de406b92bf1c6e2f6a184c017060e169400b8307061251144e3430984a602e418380170c9e190c184840324c64adc37282090a66035c17d430993ae136c4f8430588fa4afa00bc307167a) (ReplayFast.packedGroup 6 0x2a3470a8a8d1a923692989c0a305614bf6340827112e14be636086b70be6214a977d143004a087c42a485391ea214c01252d78486497a967c681043e103c30b52bd8d0217d410e8614a55f1adc8eb850ca55b3da490c4ddf8a9e3b140818ddea5534ecc2178d8aa54f30647e690d4a54b100443a4aa9955216c48d84f0ba19a08fc21986c10c6248d478590d0a3d30bb48f4529f8cf2444294dc3d5041209c2946c0a101464a3294bcd7321a14a462f3865aa2770da489d4ed585123b52943c60f0c2201344a0422984524d6c94341418b3e0502947cb59242e2e92946d3c902b14a160ad928186c64b2a7a9c2091ea549fe1088a308ceb11d433a527d8c8e24ea1ccc2c7073149ce5fc80eb134d49c60758a16a4df29d4075893ca4db168c5e1526b811602d26e0c3672275199e003866705163702934c16115dd497e176929ea4b30aec47552558db21b9c1da4f2ba47a3caa925c59d01fe20bc9cf523d81fe10149cf448b89162b92919c50b1772102c07f8532a463138c20a852ea45b18d457f522586d2075c78c521f8bfa3c1290cc2031d45484e174838d1c092e9e08e886b07162e9a903c273276d038e2d2859b01c540a635d939c90370e3440d4f2ba0524d52569c3650b3e3caa542c417150a2b4a200c09306d6167c73c92070345023e2cf808f0801480e13a874ea1fb05b41ae4f5381260dac33d859f12ee1d3c55c8e79034609d405980c5217243f42624d89a082349a67bcd8920d233da795cf190b523caa46ec593149e23725c5c48b07e217f443243af8cf63d9c0ed83ae8b5305b407981a0875f19ec2cf83690e06483481983af076a3d347a78b8b1f3216a407993ec90e7167c34183690e0648447a68f53012639e49c680c50b52480c1d845a982fa16a43798872a4231c0c1c492eca40f03145a34b8b871202242cf836917164612901c6f9016605f42bf84c0a3ff2d9468c51e385b2208a8cad221168e4c12795d1951dce09e40124f1981f22b4a5c5d38d018a2d1c78c817c911322245c54b658046478a470cf2b11c22d925c5c1df1716140c5334ac59eea2b149814bcb979634828f9c2231f9547c69ec936d1a55479e10a828ca3bf022c27451cb84be4f628dec2dd1b0b08246c251bb8bc61caa5e5c2792661175634a8bca87fb13c42cb83fd0baa39bc2ef93d5014612f28d9c5f70c671a549ec84330c6546be01081769437193c50d488185de22028d6c47504be19d28d5d40d2751436e089836c8a470f942914d859c0a49ac86d4a91871a0ba41558a911c461cfe36d873e95231b0c1c682e90a0e0aac36d86e91b0920163618509152220126ebc5611efd352e5c48dd6968b02e45a24cd18a5a4e742959375020122062ff88809337163c4cd4af180422bc2103c5fb040d2c362fb8d4a8edf17f43b7450b8a162c3246fc36719a10d361a688de8e2f166438b51a98b3650ca561c5ef158541ce3849072996b0d3c65a4de58b1e379471b4fcba0ce3f2a21ec43d0645453622781d0a1e743cc0d34fcb8d9602e400b93831f961a542fb936d10b619c436f9104a1bb437c435838b06ce502417492510bba0b6486e869705621b7c82c914ca34f356437c51a585a2252a8d1c33303c20ec28d0c69518c5467e248809c846f0c9411b4a5f8d86297a8cdd34d1395297e33e8a5ea32710cc8318ae2a317190c32789b4999b333421241e389ee01b40f15177a87243fa503c36b140d404e1b292c890a7047c429404f811a013a5ffc0f9202518fe174838d06c650c4836863f17fd410e8218e6ea12b09c484a915aa2eb141c49f4a9986c60e3454c92c8a2cf0e34650496b8cde25ac37e51618b72291a4afc6b712be4e7a8afc7031e113ee634b886a974f3ee45d3928d22ea15028aec50707f64a9c8adc40f140b0fec50245ed9c8a38dc72b83c30bd9456628393b3023a10dc4a683fb15b1454ea1f80be9767167400c80ff1765453e59a88c0a29b36dc836420785d6081a8a4c38705012fb61928beca27b1c241c58926a2770e2c3be4f7b9ef6494289cc40707ea348289ac593223f1a043608f70a23709e45dc4f678e063d9a881c1e50bad43e6340913e970f1a5406e8b87221143ae05582b0a1cb1a0415850dd8e060e2405183b0953f144c54f50c78be21b048725097a03e3a8a841c2811d4541b67c191128c7f407c31f50198e124062833d1bf002d41965e8807b14e9417687f8ae4a0774b241c6800d1fce2e6c97d4f1b8166160404b45ad84ea16b2463cf1b118d409651488b70a96285a5fbc5f71a9640925cdcb9b17ee0c8a816cb6308fa2db2812c5f70d7a216e42d896b0ced408e34a9334a01702a49b94ff7922211f44804fe7801a06741a986f69bc71adc6f186fc9fb73ce4900853e9fa324ec505807b136d3c6e16a8f1a9f9b2f74602847d18313f2e6958a2a9f7f2e145d2847d172d1cfe889873f0df13e963238a8685473da4151419f90b632a434a819e9b034cfc2dd8d809f2b099480790c30cb53d563238a0a9e7b191c5194f37942e191c5fa4f2b8aae41b2470c55111c13c6e1688a569e1f097c23a80ee9683152494049f193ce191c5ba443188622d024d5c9ab13e13bd633c8a3b04893aa660789a503922e82734c469015a11ba70dc8b5002d0a5e2cf82969baf1a541c78ab09bab43fc2614dc7858e48f25d8cbb11831)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f32414cf03100a30440718b771746202c54482d313564cd43438b5310522f7a5a9c9ab266a1a1c0718b7710162a241b28f0317464b543b786ef10664cc426d91d09357097c7818ba301c62ddc4058a890be219e49334805a1663c0c5d183950e2f0b5451845ed872e0e540de82c71cf24b6455c40e3a4fe1c5c07145b786d60cf61cb81bd1589038e7818ba301c62d341b889a7272e269c7818ba301c62d3457f8e9102b6058460385b7233a4b045fc40e396a6269c19e8c1b15fe0b844d58bdf05ee035c93980e3182220148d88c0709f64042071caff16a60b8419e89ab05ee49cc4d3833901c617b460349ab96a6269c19e8aff05c2512c17b8bf901ae26ac99d4b53a4fe1c5e57f82e11e062e8c38b90211c6a0bda38bcf03174649fc1b58aff2042082438b8397072a10740de82c704be2b1437282a88e2f0dbc19f833d18362f7c7818ba3182213ac60b871716a5305e1b786f90dee168c34385cb07261a825a9caff05c20bdc06b927f0db21b6c006842700f2056c6df8df70cae097c5a94717837a44ac51844bf8db61b641b580872802340a19ec4bf067a0dbc57f902104123a6c7d74317862e15f606b8f74862f0c5c73c44bf934e0cf41b78aff05c23c0c5d192471822512c8ac433d9e062e8c38b86f70e0230442be89a7272a097c923833d097d15f638b86f70e02304437e85a30dba1b6c7818ba324fe2bfc170833920420bdc10480d71c622f7c27592f50b9606f421381a70afa01e428d84ab0a3a2fe238bd1ab272a49fc1b586871e062e8c33e8aff05c240846fb82f70412056c06b8e310e2e2f7c60884eb16a61a8433482c727860ac460b80790c0a12aa9cacaff05c2269c6fb815b02c2301ca2582f717f2035c0c2858f0a122bac2c48d6307aa11d42548bdea3573c0c5d1825f23564e544d3833f272f491c608539595fe394c7d7d27f06d619f47818ba31f5e0aa28d5c25f24fe19f457f833d097e0dac8108209010e0aba5a9d27f06d62bfc81082090e9e0aa45ef8921858e20a225fcf03174649fc57f89a7067e30448108c9304120b1c5a940e39e062e8c0e48aff097e248407191ab17bd038e57f8f03174612fc071527f951249fc57f51599d9e2fe2781d39722b23c0c5bb939522be4e6638191a6811f1a0c279808f12b54e5e9ca91590e064bb29cacf0307122dda81dc4f3012d3c0e57f870322b24e543408367272e269c81d8b4d05ce4e6460d944b21522fe406b8af3176a4ebc6088bdf180e13ac7819178a7332bfc9ca8ea59d4a40829cbcaff272a1c0c9cb836f204208248df8f08a72f40ec5a69159272a1a047b38bf906ce1b045228c1111fa24840eb937317be0b9c275902105ee082406b9303083a056c12f819d055201e416384a70d4211d432b80ef18354e5660b8aff20762d344c38a30a53f42a45a651658d824a7a8acca8915fe40ec5a692c3146140ee81d876922b140ee81d8b7715fe3dd48ac80d727de45945fc527fa54640828acd03b16ee2bfc17089a705ee408406b80e124e60824490927f1c52456293fd27f15fd4cee60b8647146149fe60b903b16ee49fc81052a3841a28c2071c0e31241474e8e9865aa0771344928903b1b6e05da81dd2111cf6097c5448a3115fe39fe168820d051939ce4b080eb166539c65058adb041a29a2663c57f09212fae9168afc8ccf199c5f54cc180364e52223ccc1088e33142218cc6888f111c2258e7e998339c4660845b1ce51a46348848695f7064c05f475ba4de29020c9d3c5064e064c3609382833306649cd4663881a4cea0c9ce7b070e064c36c86630ded064e1b0819315f506669c99399254629020c9c6e12812064ca088f7a83274e5c73d940904f24f1492881970db60e1c1b081930eb6066437082e9048640ea9cbd2510dc205dc79c8019004252242685393945e4e645434b25964a2c6a9b9c3690d821c0c0a0536986ca230c1c692cb259227940b6840d267609e413980be922b1b0448a440d881a09c49a2533b8cfe1f7c99d8d20a6cb08249d2536387124d8690b8f08975b152c5d6426981c209a290bc80b234d3aae1678a549d4b08248df4e9d85a229561069216936b26d44f782d114a9335e7528cd71d56343c74e48398b2a1c042db8838a6bb087c10e80249ccf23cc35e43099cce0c24599854b16854d6e8cc812091e707e447953558d7a3da40689342a6a3030c77b8d18913b191c44e5275834e068c062936a94df29bc93a8ae0a67f01340238970887f10dc21f5333910a1ae404e532f880609c2991c6570d41499e9338f2c951f141c1fd840f151d083e10789daa6431c247a0531da4ce0a327a0c6c11e814c5645f826511d13f2608980b305613d76219889e915f233c57b854b15cd154645785570aa2283a457c8ad0a9222ba733c30911b1397e29b8f688a6b14d47b4456789463d742b34e53841240824ffc6d51406005c4ff89930d2a394a4ffc6d5140627fc05c80170016419c8c788b51c8e3d6472f415782ae06c44554e5f8c3e397a729ce671ca622d442f83c3237e4cd40fb804d0be2313c8f68fc89ca71a6c7295075898e127483a52fd815e069a56ec01915b91436286852e9e8319fc7a052d7a7f622fa81fc6db207d135675c84d51d81035606a8b8e936b0b5416989b49c2b0b3c4a5420784e6081a6d2d2d721a1352695e92fc951b) (ReplayFast.packedGroup 6 0x55a22fc1bd08b2020462f805119ba02ac22f806d08c601a475f85d70fba1fd40998dad0c6210bc29c8dbd1ed2214c694445f8bae214222cc0811d7a116475f441b9b7a0f7e20d8eba876702ac1c0c69f1d61055e7bf8eba824b061c66981248177020434e8ebc810302cc05380ad1ad2337401480bb0102017c81c845f205502060568cdd0102117c75f408181023b0c0588e4702ae06bc0d68ec1037f1bcc75a41578e461d9438f900d0e3a423c05d80ad19ba02c472380a71ad202cc75881571b7a061c8b78887039a3454743828307263ab47e381f71d6a0ce473e87371c39055e38f900d0176020476180ad19ba029c6b480b11c8e02cc75881bf02ae0e0424d83df0765106e0bf81831c3a03148be43df8e3e403480a8cdd00a211bc7e18f570cd63ab43258d1509aa060c2bf8e1c876702cc0568b2901663ac40538d69015a33740408ec301761c7c80681bf0702055c80a80510162391c45590a107663ab43258d1509aa05fc0c1917d1c390ece24d80811d8619ac24a94630fe2395c75b83df0d0247221c0d0691ff20a0c1438e8704df33f4756415781023b0c05680b10166317c1e4826f08361b543118b29166a280c0ab853919ca3464833426f87921c943c5871f201a1c7480e80811d8602b466e80b11c8e029c6b480b31d6213dc2798b291f864c2432a8ead05663454143938702fe060c13783911152387419c90a102e906fe38f900d015a33740538d6901663ac475d940f1d7206fc2308b291d6e12844508e0f1ff20a0c14386031d0e265c75641bf9d76503c75c80811d86317c0df802105af031c06483b2837f3afc3918765017602b466e80b11c8e029c6b480b31d6209740df85bd19c60cec70e817f22d106fe05680b11d7e391c0ab89fb0a76170476040bb815a33740588e47026e3afa040cebf0b6a3adc0598eb1057202b466e8051014e35a401480710162391c22a94b50e3a020476084d9035e1f0a040c0b3015a029c6b480b11c8e16d475b8cdd00521154a5a81bf0e3e403409b8eb1010238740c183811a2a01f405d8ebb1d5a0a0c6de8f87009219b4332860f0449020638f900d0e3a16d475b80b31d620ae40568cdd00a2029c6b4802900e202c472382d729061f0c75a81ab1be6032c04084a11d7615fc3a18fc102fe34541a98eac8103020403f828702fe3f4c75642d789ae134c75c8ebb21f641bc2798d2b083506fe392878b0e3e403480a8eb105723374028824b1d0e45bc7fc908d051636f4250817f03060b5c75d8e1d037e0314870917d09b23b022dac0b31d620ae40568cdd00a2029c6b4802900e202c47238c5f0b6a3ae426b8ebf089652d438e871f0e4a1e84a4187c3201a1e2c75a81af035206ac7608e1d1be625dc743908d051606fc12582d692ef032c05680b112ee1d0418a8e5f28f525de0658537084a0edc68c48d590f636f22dac46101663ac415c80ad19ba029c6b4802900e202c47238c5f1d7e04dc4bb853b1be623542698ebb095a3d5c2da84f891ab06ac1e088d522f6092c05b85351d6525de0568cdd0162391c75f813701663ac415c8051014e35a40388ec10b8213640d78d110e7605fc0c185611fb63872098ce4719ba04ac0988fcf1b79249651d824090e71d7c2e282d503a505063608140900b076c4394717834a097c911431786e20c5a0b7c16f0a2e358a245c69709c90b3e1678e7906d63e84062848b0e9e24949ae448b859e39e41b58fa1018a024c360848b26ba0fe44bf8ae521fe0d54766448b859e39e41b58fa1018a122c38b93450fbe043c1fc802504e605f238bcab906d60b3c7d08e79018a122c36081711e3652a2167c717059e122c36085f11669122e24585f123b24d74901802489170fe424542cf900a0b3a4bacecd165d0b3e1b5859f0126069438b86c10be20b3c0698fa69073005c5d28b4f06e22de238bc0930b3e0dac36087170282201424c914325de05bc52781a50de202bc06394c721a5201634083f91f691c5e0588096859f4d744bb40e39e062e8c0718b770e2e269c167883917f2201460881c915fe49cc4c6815b25024a7a496c1c90736371c8fa48399d9e20e45ef8f0318221c5c4d382cf1746038c5bb924706de24b40ad89c7231924b6285859b06c6444c814931e90733c0c5d18717134e30440e4883901c62ddc167849b09d6491c2e5836f0b46141c37e853d1efe24b434b4839859e3c0c5d18717134e038c5bb858f12ea38dc72b883901ae30448c6815b1556266a4bacf0317460b3c0718b7706c61c5c4d3868315e63044923836f0a12163c285939d28610b3e5448717134e0b3c5fc8aff25460d7a46bd23925360d7a414d2b1031d0b3e5188aff15121c5c4d38f0317460b3c106903d037a0724608870126f6252c27a8bde8e2f4cec4028c1113562f7c27588d701c62ddc41480bf0e2e097c60d897510d2301a4bac47d22f225d432f49ab91ae038c5bb8805105202fc7818ba315fe4da47268b4c91af3c0c5d180e316ee201441480bf14620b5457f82090e2e097c60d839506de0e6c71c82fb05ea06f45a680d70d562b7c73c88d70cbd1c5e0718b77100a20a405f8aff0e2e1d3c10490131c722d3238bcf030e2e2e8c74589aa8e2f3c0c38b8ba2935720145ef80e316ee20a405f8c1b18220d941ab835b15fe1ae41748171169a301c71c847d1eb6)) (q (ReplayFast.packedGroup 6 0x3ae447a8057076e3332065c0711fae211c41f81e30fb500260d680031ad201c4002845901023af402880291d7e171409b8009296a1c743918feb0f861d94744837719c60cec7f18e1d02fe37cc1aa874c800711640408ebd014202940518cdd1d62391c1c981ad1d7e347c004800302ad00262e2813720e252d2002c45901023af475f826f19ba06d46b480a501463ac472385c5026e001400494b51d6a1c8c1c981ad270100260da8d6901023af40528eb1001200ae34e86f31d8500160658eb7036a35a40518e4704de337400480811d7a317c002802b005a36f474381bf1d721e546f9853726a106fe0da8d690146391c052826f19ba3afc00484590a7637cc59481ab1089055e09b8051035a520c43940cb9d7e09bc66e81b51ad2028c723813701023af42e280a51d62002422c80cb25be1c8c39387650f7a1a7483a8ec31d76055c04d81d3072606fa0dac1b51c8e09ee05780ba836b09bc66e80291d7e002422c80811d7a1714a5a81370e3e1c8c393900d0eca1ef46718e1d04f63adc15c849b093e06d215cc45901023af443d807f09de36f426383de84f709bc66e8ebf00521164a5a87270f7a1c7c80680811d7a171400484a3114a41d443d841a84df02ac05dc0bb1d6105ce0508d690152391c43d8dbd00fe05cc0bf81830ac208962d88e1c83d702bc75882d10fa106e67588e8705ae41047fc41b5a7163aea0b9c87b00fe34bc20d40cb8142337475c8459005e017c38e80811d7a1e8404f400981023af4760805d001102ee040869f1d7901762df8ebe8013020475e8ec10996116402e8eb9001235a40b98e47015202bc66e8eb10052005475d849f002625941649044802b02a466e8029015e3ac405d80811d7a132c22c801509de41143db824b201a1f44141828704dd00560578eb101523374038805701023af4265845918be126c25182b921e23adc75683c322120acc2498655002a1dfc8039053202a411c880937d05ae06d46f98123009a3874065935a802b0a1c159805704da3a9c0f580151d0e4d0c8c4864b036a06e470e80cb1be505ce038805701023af426581af02e6400c0f983b319b905ce05d80811d7a132c22c822519ba02ac75882b705663ad4756827b0f721edc800900d02e64cf475d417381023af433582b91ff23a1c0fb8f8702e60a0c1a9838101050ae624d84a326120f0c75b427b88b2020475e8c5f09de126c24f84251d7508960d780811d7a132c22c81f30f721f24277849b093e128c75d8eb7296e44220f9c02908b2405413d40bb80ae020475e84cb08b23b0c05d8eb1015e391c1128ebb077a127c27781f30f721edc15c87a50d21089676180bb1d6202ac0578057044a02ec75880af1c8e06bc0408ebd0996116434785671d6e0ae43dc87c909de16bc24d856122110ae622c900128d9089666e80291c8e01c40408ebd08b2108438e827a8013017475c8ec100123aec0528eb1014233740408ebd1d82116415c82251d6d0ae6265802f093a292482242259d760ef40518e47035e0294758805701023af42658459044a3ab48c4864a844b011c75d80a50142020475e82b905ae0a7c7c388a704490b5e66e824b0d263a1a15cc3bd01023af42658459226500260518e47035e0294758805701023af4265845900121c7439390150f421ef432582d709de1a7475683b709364c2476140098146391c0d780a51d62015c0408ebd0996116462f82b909de1a7424d8ec3084a3ab4325800920020b5a212d0ff261100260518e470142337422c800904f50b5e22c80811d7a132c21242b98146391c02b80811d7a132c22c87b90f6a400415c91c308410ae60528eb118be0ae41598ec31d5a19ac16b90ff09250b5e0528eb105663ab415c8ec30142337404084d51d7901760408ebd1d82132c22f805d1d760f2416b8d690142029466e8eb105720acc0ab8ec31d5a1ee4984901509ab022c2598cfd1d6e092c3b642d79d82117c02e8ebb01023af426584d50e5a1ccc80a87bd02ae3ac405780ab05ae337226acec108be017475d83c909aa337405580a91d62391c15c82b31d863ab4984866b09363df47fc887b0b223a1c6de93a303ee37a226ac05d1d76020475e84cb09ae3ac405784d489af0f2422c82b90566055c7618ead0f724c2480a849b1a4e0b243e844d580ba3aec04c80811d7a132c22c82d70e3a1c9c3e287bd29710e060c18e1c85af391c014845904f501760408ebd099611641c087b90f6e40543d2900d00ba3ac405280af015635a47238cdd005209eea5a8ebe80bb11640408ebd18be0adc15c82b31d6a3b0c756805d1ad2127c7fc8e8703ee135475b804d04f6337405482d711aa391a26ac485114a15842b2817f1606387216bc3c108c60b5c012427b84ba349a02ecead058e11640408ebd18be02840518cdd1c8e2ca46f88d1300ba04ac7438dbd053e09ea1c0c45901023af4277849f0701117e0408ebd00a60e066b480a50701055e22c80811d7a13bc24d8f7f01023af462f869d1d8643c41eb405381023af476084cb08b201c422f8df300a606e40ab445f81023af422f84d39c8e02bc1c0401399ba00a40288eb100e2020475e84cb08b2127c4b284ef208a0a0c14387b504963ab43ec80131f8e38741a98eb488bf3b040d7807101023af4265845908be055e3e1873b0f6a1584277849b093e) (q (ReplayFast.packedGroup 6 0x51043c0911d205e1b9c30991bf0bea17cc83380ad015602a413e8493014249d40818ec515ea199c534406580ae01940418613256e17d4121408380ca028402b878120ce46fc8178467080e02ac0548081232e020c36c86e524aa177c4638eef1d2a3b4c5968d768107184489f8a3b25f20912040c11321c9019605080570f02419c8df902f219a038c05680ab0d2e36b40328a0b08c648dc64d405780da015c2bc90cd007e1b0405687df104e020445a860f0d2e1b6437a82210a6a11a2040c057007e1f7c41380a90af24334817846307fe100c1fa90d103f207dc5a3808301421b041eb91c10d2e44c443588db0666019404040838806015c01f83f5168e43440fb81f907fe118c3ef8827015202842bc90cd205e1b0419b83d723821a5c898806511b602060718777047a373a02bc6c100ae118c3058a9e80cb000430e8a1480af15e402b925f116a0084866902f014202b46b986810eea124c02ec0a1002e016607180011936282c1198b2680af00842bc803f205e015c08f88f5064601b445a80a101560cdc00f9149073a25cc6b94057a05e01b419940538c7a285a018c353050100be4ca864f126100ae1e191711efd00567bf853c802717043e094b4801341f49c140058c6a18e448f40038c063392000c0011ad2029405d400180063b0413d8e4701023af42e184cb08b201c400484ef0f6e1ed43dd900d0eca00140e8807f000200a42108cdd01563ac41658082800b004c6de827b1c8e00140bf8183044900260408ebd0946002475b401381023af40018ec104f6391c2e184cb08b200c40c380651d6e002454e807e801300140408ebd0936127c8848eba800b000c00286bb01023af42b08009002638742c286e50dd2164400a8d69030606147238dbd015202bc758802b0092012c1258e8705623adc14584a3135d00ae00285610012004c70e80151ad206146de80c70006467485e4015800600142b08013233a3874004817f0146391c0c08dbd018e5162009c00902fe020475e80031d82132c00280d10f2605d475a835505d206ec75680131ad2028405280a319ba3ac47238d330b860e4c3b281d3024604c2009c005001205fc3c98eb501a205d41aa8ead00063b040dd80811d7a132c0098eb1015e02ac7238cdd00a207cca404013800a00240bf80d102ea0d5475680750f263ad474480031d8206ec0408ebd058e0a1c0098cdd0152391c2e1802f0726061c0e98dbd024600f45c6401381023af40018ec10996001435c86bb08b2317c02c805100524184770871904963aec25193551d6d00260408ebd00063b0402e802b1c8e02bc05480091ad2000c76080570132014c0098eb9002a3aea02bc0811d7a11640018ec1099600246b4802b1c8e02a466e80af1d6216ac01487c90f8e40548068d2705a201f2015c0811d7a000c76084cb000a170c0d780571d6a00ac6f985ab0f2e1d9c0e7812d1d7d01962518a9d1149015e0018ec101023af401781d107263ac40558cdd266e3afa017c0031d8206bc0408ebd0b86132c227400981023af40018ec10996001405280a31d62391c2e181af001200ac75a8393229900ae06681af062a04842d581230f2e1d9c0e7400981023af40018ec10146391c2e180a11be604ac3c78763202a00aa001c00501023af40048eb7000600bc66e92e50e3a1c8c39387a11fd61eb43b287bd013e3ae429d8ebf1be6055c8498eb51c3a45cc0db80d11b7a015c72381910ac215fc2428eba80af171419d907502fe45f475d402f8006002475b845901023af405580a1015200bc7588d691c8e3ae429d8ebf1be617140d581250d3a36f4761803d00ae1cb43978ff50f7e1d94849855b0f1e387428c817f22c5015e0408ebd18be22940a4817f03060a0c1438e1d1d5a0d340844003800602a4723802f1d7214ec75f812d1be500be0048eb7014235a401a80811d7a128c04f87a30f4a40340b940038246002475b800501023af466e80571d72132401780cd02423afc18a83e91d6a000c6b4402f80123adc0408ebd19ba015c75c809f0f46403401783b90ea204ac0518d69094607aa02bc53b153500260408ebd0012026c26484c71d723aec29d8ebf1be609bc66e8a9b01023af42698cdd01023af42e2802b0e3a1c8c7f587650fae424c19d80b712563872015ccdd08b24df40328d69014a2ca2004cebf001200140158cdd00ae04dc54d81351c8e0c5409d8dbc8057020475e80ab00563ac202bc009000a11640408ebd19ba015c72385c502d237cc18a80cd0a761d0475c804b22321d943c1855b0a3206d40d480ca836b42f46ee416981023af402b8e470b8a0dbc22c81ab02ae3fd47b587630e46074c813806482af055c0024057800a11640518d6926fa1c743d08feb00ae37cc0abd09301973b9470e4057800a1ae422c80811d7a0c54066853b02423ae40f08acb267a0e3c37983b71d760d3c8dc82348013001435c86bb08b2020475e8c5f1d6a000c6b480091c8e02a40578cdd1d620adc75f8057036606dc70e8df30a763ae4065937d0e3a1e84565933d076e3aec6639355093606e2065c123026a44846de82e902d1015e66e80291d6201c422c825d20c1002675a81bd00123374055804107563afc0048cdd01563ac41c982b7035a000c6b48071000a11640408ebd0b8a032c0918133025a36f46f9853b1f9e) (ReplayFast.packedGroup 6 0x2e44ab45399712412481143b7876e26f45018ce50a7227ec2ad9373125d156e926816b13ed14e61db89bd19ca19fc36085970ec227741709373125e512c4fb902108124d921dbc53913f633944618113076e280a29cc5bd0a72280c67282cf076f0edc00b45398a7227ec50189e9125e072467289bd249a45b44fb89b3135914e64fd89e91156072c29c81e9066e27fa29cc9e913f6072c67282cf22da26b229ac365262113be5bf82d314c513961b2835689b3083417d44d785de226a26ad1c502ed134e2f3909e89970e2490b44c7a83629aa257c32f026104b634a92e90259128e0a191ad249d122e2838f2a890b0e3417492fb0bba4b2a238c5f1003a103c8eb91c11f8e09c222fc0c70d721aec36d86d911822a3c2954459842a0b4c14982fb030e45b2227c2152041109648e86e512911086a1c822e883717dc5c08677161a4f642dd93bd09221b7c64a43e987121bdc8fe86950b760c0a1efc5dd28510ee61c381f282d305a446943b78136229c36085f10cf2386c83383d1041e336c82483d723822fdc1ff90ae87670ecc8178b708767193c4f143ab8b3625621cec021023610dc9a5438194a232c452b434d8d122a2a19dc33714250c8645f8a4101ca29d218fc24b1fa2065218ad0a9168506ee0dd8a5085af0d9c5b342cb81c22682164c91f056f084445b42a58806386a122c245056e232a122c24505490ae63819126856f190c152d02f119d09ee2cb834a84df1b042f888d323b2087413b8b3923d9091670d90670c1a182c32680170c7202e44628633119908f69b68fbd055108d6832807b280908ce4d4899908fa262a112cff71245083e8c3861083f316542ec41f385d241b20f5ce731541078e8168b7883a717cc30a41d19f7641248e041cf92024de445141bf8dd61ad41ab41bb841e2d220dcc50b200906de5e3835c836b10cc9a585ea83571e9c59d41a99b26386a0cacec5210d04b638186c10d2a04b45c041918d82442a0b9d30d07ad05a62f8809d043a087ca17848f004905660ad836f2229055e33c8b871169052602180c5032a0402098c233000104b633c90231b46356a085c4fd021504ae2cf836b01261c5c3a74015a77a0052092d42117d5041e104913e819f087c48a40cb9ca6419a05dd02f17de193c50740b7905632e204fc5971f95026e04d9383132639dc05c832f231602e400b822305b6193c32189ef13ae26d474a809f116223f48c98a6e813f190c05c864f13ae0b7c00b8f2907360bdc1b781bd01ae4f3c34a815908ca232204dc09b1f4a26da04dc2db118e088c0cc8e95065e39dc14690210106097c4f88f2922da0a4c17d82e906de061c1ab836524fa269204cca29173a304c5418b711d562bda041c9f30c8e2e82031c083219a004c02b902f0d8210e417e925f0002027c05c90bb01c6187c05d809b139a02646b78c971b061dcc05b8fe1004a1c74013804900c638a400380e5142d02ee041925f0026433485d935d03ee369445a8f868133020c0098057219a02e4817800101c6187c30e86c1013233c405d8cf88133020c000902f219a02e4071861f0c3a004c17e86c10872026476f8edb017702dc6d288b50d2d02de0fc8b3d1ed1027e02b80830026497c36080450fbe209c7dd822111ea3da418f8539014e11c204dc09b0106015c59480130d82027c7b48539016611c204fc08324be4334009809f043e4be4413409f810643346d288b500ae2ca47dc82da8137020c02b8b2924be4bdc190882707160b6a04cd0811a4d020e36080830bde004c0fa90a3177e10cc86882a48107402400940658c7a038a009c78120ce46fc81780131466020c0718065146e4352032c78120ce40bc00980990c2e1b94a208a170c2617d435c86b7237e28cc04180e30d12179c03289b7019e056c04d887d145a279a04dd0671fa224ec70989cc813340bc3c09067237e004c04180e300ca26dc50583d5080e0fd404c809b1276493c23a87491f8a28a204dc50f20ce46fc51986c11252164c3ef80cf2332056c0b889db1b56279a04cca330bce0262041d02f0f02419c8df80131466282c36092b7095e44fc2f790cd07aa0fd4372809b0a1e28dc5d787cd1451004e3608083256e12bc2f790cd07ea026c2878083219a44fc25786c10bde40bc3c09067256e0fd404d86bb163608fc8df8065232e1b9c372944900ae2ebc00980b304c5004e24b851307aa10cc30c843904c6029c058809f1aea048c289810702a214dc0098667148248e453a40138eb6323c6b282d114da096c66b80131c75027e2938333034e3b146dc8dc504ae329204dcf9f2209020e032805701361a1c04f82db01061d5204fd02f20ce026c343806500ae332c04f86f7048e0c3c1c588c719ce096c74a409f8db232b204dd1bf00ae027c34b809a813f46fc032805705b61a5c272886b048d026e04d825d04b2336204dccef04b63a7a041c2db10d60e84123824e80cb40bc83391bf00ae450c089911d27861a0420383f521a217bc071824300ca020c7514099946628dc34486588107097c14c8ccb265628ca032c6812286044c9e185ef0486419c2f091bf01020abc4b8825f00ca28cc99480e280cb093c245868700ca1c0c0578337065e2d5c31f40658dee082c1c6810c80af01b4032808308ce015c8df902f06660cdc7858fb8810701b402b86170dca)))) (q (q (ReplayFast.packedGroup 6 0x238479943f5880e408453c88e8860717bc2fa821f066e4be20d9c0450bde1ae42d3404584560c0c00d803f009201143818bed205e082436086a50486199435e82dd0172038c17a863d139901160248e23043e1b045df902f08721a9405c82db009200fc0228209118e0fd43d581b30b4f40249a944978db61b7438d41b3823a048c17e82e902fa101c0d98ced1afe37f424b8e2a8367169c5e6851d0365169e0038d951b36328c24bce0326f906ce7138ce91af237e40d9911726f9101e573902116d50fd619b8ef11dd63714673851d026a242a181d02f06061b045df88271f750c3e050846a86071b045df88f5004a1af40fa831b064614dc86f422ba05e1b041fa840711ea0c3c009860b04560c0a18ed207017d0c4e20383f511ea1b0421985ef0bf62c6a187c40707ea23d41ff86c1062646644a0830f238219e490a430f863a0e343608313080e0fd447a894123320e2c1b7902f07fe0c3c0898681043a0204154906700f2097c24b8395149610741d981e31b7e2d8a24bcb9d1f7e36fc5c2430f871a1b0420383f5062646641ff8497063a23d44a0838b06de40bc13f85a720ce4c2c463830f072a3efc77645a787160e341b7902f0412005c26cc8c709b10c763608313177e101c1fa88f5128246641c5836f205e0c749ae82da89b30e549478a56863b0b1c1ff83d520ce0b6c08985ad072a2e747df87cd17090c4e30580128607101c1fa88f50d82183430592870d7a07d403183370e060e2c33243018da62f9a11fc0bf1d8a42a2082c54f08661364381887106064bb43e040698a9e478421982e9071a01a4973831d20fa4d2c11f8f8506020cdc13e92111e7101a61c682e90a9e01a418d838d05d2153c8f0870310e20c0c976920080d30ba429b91e1071a047c180823f1f0a0c4c8cb9201011e01a44f5810528a501a6043823f0866007403485a70dee1b6c131846f0162012c68145a79aa641649a382630dbe517405988f08607153c21985a71b6e0c0a2d3c0bf0f824c0226cc6bb1e390fa62a791e1115e13642d387030eaa1a5449190250f620ccc3dd863307d2445497692011e7241f23ddc90b25823a749f592ed11711ec626c85a71216153c8f0891109fa1f543d8863289b313643dd88ee89b30e2c19984d88f7740941b790268b4f153c2198337204a191c5a586c1219a004c03185a722091ec638186f90efa168c1b48bc327d5136638384d927d644ec3d844d98e0e05fc76288af0f76370445c84d920491eee383817f1d8a1c1c45790a906111ec63838333204a0c244578623258622e23bac3330ef91b4e488854b180115762ee939d245214b220bd0210e6d0c6608180a1015249d20f6c7bb0ee9051e27b814682bf104420b8047156d04de2fb83190a0e355c571859b273a330459a930d05e5015628385190d9615743e280550da6071c09b803480ab131c1088bd4806b23e465f8cb9195e33146468cc3006a01540f691070776057c7c94137849a04dc7248d4f1c12392c05b87b10a76393a09bc1371ad91f16122821111fd15761f1824d005a1f143e481370aba52d23e4ce491a9e128472547c59d92274c76846d38da608444c447c1a24232242a147bf819a04823dec5071c463d642a047bb857610da3dcc59703211dd63ba81028a674aec87185328f6f03348f547b5803e00647ce91ec8f4b030c7828b34896f12dc27c47638ec64dd23d0c90115b62f4c7658b628f2f18d4071478f9eea0eca3c5c64316891e069f093f0800b001448d87778c86038a3bac507113d02de05b8de68ee733244218dec8edb505c303476781ca48e2369c9470da625123b2c4eb182e0e520dbc171036d1d8e00f8fe915b91d460b6876f0fda137433d93310dde19c23a1c3d523011cee1b58b668e6f40bc319c8e90c66190c47146338e6e23a400b86790be2005c32686390e5e18cc4724737817223a2399d24920cd1cbe1228ce5205e23ec3978209017238e4468472fa05e419c47d4727872a408416382091d360aa2125c1b104961542392ce070db608022a8d02f116e15449fb45598b323d922a8c5511d9e15444568559116e419c104824513f20d7c44a4559a28a154681788b70aa21c942ac82a50b5d1c9645b82451392419a2a8c8b70aa2419c10488b71e660912391c171260d132e38184ca8e33064c9a747178bee487a35ac59d246516a61b285a88bbf14242ef469d8e12249a349d0bb16c917ee2fd888c8d232c3442d468f9d1a05e233bc40322b9199e66f921a8b5b19f42d646658d762e6a325c5f11b4118fe2888b3e822f0da408b46318aaa2822311c70311bd187685b8c0a8c270aac2a745df804220da244c59109110c0e0c983028bb3217c04d45c58d0619fc04d45c381ca0f9491c45b581c24aaa2d8c5ef0d821a048a1820f23da2c6c1748b248b5f40bc2ad4329925e156c19489bd064e39444e790ad11550ca649785b113d20ca42da89fb19ca156c37f85af02522eb44fb45b593f6156c37f89f509d6305c92343299156156c2d889fb125e27a40e48ce50dfe16bc19489f7112227d427585ab982e0e5a194c5ab0ab626f419489cf23de24ba2d7c92f041226f42d785aa8b6345142ad45af92ae156c19488ab01c20bea1e8c3d123d916ae36a855a8aff381c2bcc6db0da1159e59193348ab7280c2ad820920ce33922adc9bd1406) (q (ReplayFast.packedGroup 6 0x42407b82c30d862c82151c4d10212141c151852b273a0baa151c4d1021200d408985070d861b942948a910a19042622282c3006a044c28386c31c0e04247118f010a361b94202843d156a0a8a2bcce23080a0092018c11f23d200c419144078586141c2a083c1086e141c3618f0113d63424203450da432420a268c44507c6264a250c59b104911161618f01088e1284222868109a2047c8ad861689a30b0c78084471299128608e894c888b0b0c780860b088a17cc2838d5307c60cdc28684a115d64d74268817923d11436305895e8943111422382c31e0235f44a644478a0e100c7378062888b1b0c16185071aa63c042fa85f3259e214a21fc757044a3c421f1c3e30db21b421f1c1130af21b0c37f86ea85d7101c08042a38c020a8c90c42c38d720b0c9b782ea85db060c11942eb85860bb417582e9006a044c28386c31c4614ac8ff86e521050b0e16182eb05da00948ad83f319c90ca6176915a8373166c0dc42c385d60ba401a82c28123044c2838683012213340248970858700740898507273a1b942ce933f22ea388c39a9082849f02bc52e40b7a952226a01ac507006a0bac17680b7049e0b0c87a802507924ecc887430d815e068a161c0350d720bac17680b7049e19f408985070d8619bc01282c30a520f045b386ed0a790b0e01a82ed0cfa1ae405b85070d860b0c30791fe858700d435c824f05d60bb40128865212a3392127c0b70cfa012c0248043049e166c7e484c4849f02dc0258665006a0ba405b80490cfa1ae487b80ff17b63f2c00e82dd0922035c33e82f701ba2faa05bce37049e00d405b86b90a0e1334852867d02263dfc33786871c46013420280471f960ac42bf8acf20a9093e05b824f009a388a127c0b7049e011c711424f8a0e02dc266803505d209347e58e370652429433e81130562388c9d982e90a0e101402087d90a820c340598444849b19f40898731011a2ecc94584be816f19f405b824d097e1cc2126c03505d60bb408980b7004a09341e083292766042447590a505d23f2c2ef82c303d21f64369824e8653141c6fa8724858700d417582ed016e00940849095064e264a127c67d0586093c22342c381662962127c0a121d5093601a82eb0a1904463d0898a82130fcc71140b7806a0bac286803505d60bb48ad8226806b00d478085fd0bfe2b8c7118e070db602dc08f8025080a17c4368800a816f00d4283851b1c463c043618717087a10145c7405595c63c042f8800a806b093c78085ff0bfa1ec419487c90be22b8c33e850705061b0c8ff82431b162e3c013804b007a010c9ce8d2501fe239c7f886db021219a4336824d040202cc01a8111108100d628388e7049a07a42f882fd0a32150438b84390fa21f5c02a8551016e1dcc16191570ee23f84806871d00c232341f1803500f909367e581e9066e1b4c0008e5d1c7a32f47308d51049a1284505424f9e021ec412787da8653044c28386c31b162e3c07f87c4849f17f42f885ff15c6141c361824323fe362c5c787bb009600f407f8717087e0ca4088824e8fb7297c19387b11e0217fc2fe87c90be22b8c28386c3105a1eec8ff90e3171e012c07f88e71cae10fc7e587d997761cbc5668b61178209a44c247bb8226141c361848b05b21f123d8cf010bfe2b8c08f87bb07161ec23ddcf0101ee17c43dd47d7993a353465b8e3f14fa390a3e8d14b113a22a23e4c67d0a0e1b0c44282771b1603140a48d191fe11f1633e82bb1a323fcc08047c18e6e408412247bb823e008400f850719ca10f449f82ab20fa1b6c368833a8ccb15e4155456393e624ec0e48a288a27354c19d44c19d8a36a221ec11f0e36158c21e85130a7e101c8f48021269641f423086650dbe1b0c35f86e1210a1eec68384c10146054419d47bb823e101c8f487bb0d5e484c0bc47bb8ac6199436190850d62047c00f851320fa101c8f4853f05da1ec473e86f31dcd1ec612183228ccb047c289907d0ac6101c8f4853f2062199470384df0db61ba41c691a7090b121437b4665823e101c2b1871b087a42148e287b1172a44b404d8113015e19923d8c0190a26008408f907d003e2ba4429471b88c64d2a2b1c71b002510f620391e90a26047c83e84d11b6e05e219dc11f05da007c19d44078ac6047c289907d080e040c36187b1023e144c176838b08791ec608f801f0a2641f4176902f06751b4e5cf8b988d4b2a8c397456399ca1b04203811f05da040c204894d0ac5101e010801f1b16101c35286d30e371b043058bbe8da7007c00c82270d4b047c896801f0032240c00993828ccb1a0c26cc08b0561101e28982ed15ba354c57843038be62b22115ca53127a29049378fb314f503ce17b82e105f6279c1068a5280c7004c022c045071a0e2c1b78209045640bc03192bd116a02e426c4063808a40bc1c580f306060cdc0314303845625e20d9c0b108e503ce0d98045071a0e2c11586c100921c34181811d10ba4ec4357842f00da23d468c86bd01e611cc27986f10c12436c5764303836601141c5902f0d820c0c5df8efe836701141c5902f04561b0471492db0a0e01247b486a525521cd4887811f0675011611580450bde17c40d98b0f055506ce0d980450be217bc817915f060717c41048303080e091426380b9158229cc5204407880e02fc05c85a79d8a0bea203c3f52042) (ReplayFast.packedGroup 6 0x3c120aac507012215040428023008e1b0c295893f0db64eac31f8435069e3c2202cc0af0122011c042802302a63fa468080fb092a010405880a900b1054e0898507003a4e748ba86e5239d01666728fe9001202047de832f02aa00941fd8303086a016207dc2d903c20ae2023c091010a008c02380410d8603ec0a98021158647b20a9c6810046011c93b8024808f0074023917481f7010467240238082141c00d801f00464acc177923101f62ad42c788ec810b024408985070d86054c9568085001206cc0c281530082044c28386c303c6388c286817519c9078e05086c31706011c0518d8b20ad06ce28386c3295106160a980410012044c28386c31fe20ab47b480ab030a388c6ab804d1d5e182c1978f0102aa0bca0a9c68302a5061607e85070d863da411381758d86141c00480f51ed203f406a40858082002408985070d861c0c5da94a902a63dc40428ff127563da40ba80fd01ea03548ff417581561b0c711804d1d5e182c78088f303c502160898703176a054c16c808482a7010400485070d861b94340939d1d5e14aa042c1130142002428386c314ba0aa40428f691136035408d80f502a10356361802505e60b12048c0090666024205bd331235e0d6a048c11301221c0c5da8ecf0082141c36187d52952212c0bc849501aa02bc05180b727561a0466840d5959e13e41da80a51c5e3c4402e82ed1b0d02de089824e81233b3c0208009066a07a4369805d00120cd476781e90da602dc048804101aa05d492c91210a0e1b0c00f80c501a238b435e860102f216ec1c78de281ab496498680d5018a355a06ac6c30a0e1af455a87df0015024676780410a0e006c00c801d00ba166c0489289235102de76786d303d2002419a935f016e0354767804100ba1a0c25040d5816e3b3c36981e900120cd40208507099a017205bcecf0da607a4004833500821b0c05b86b927220354986925900b903567678009066a02dc9af86d303d2382c6d480d50142054c0c280e117e60e5c4774185a4d22aca0a9c33511461efc09340d59a7e25844bd905b12dd02de9af8ecf0012010405b80d524b2002c2cd86830812022c98240d58da607a419a849503f639845eb806f2246115a05bc0411302339202ec4f9159e398a020c0090226141c36185a5008201741ea8403080a03547cb85eb04a63d747c781b51602007c71b86e50db6448406684b1163a1b4405b801702a502de43882d9016d054e19a81e90da639847058da91f7e08cc0a9839b030a1a7c25541b18666188a09cd0510561035676781390c8604e406a879682730354020805d08060024283813915fa247c5a482df05ee035c070851b134904e6511909b0d9e155c00240d580820024383912e80bb04e471180d51cae4b6c02085a500120aec6ec81b1092211cc183918f1c460aac36d8f13066a4b6c39a85a5218e01720d8d2db008203547118dd90a0e012488780c3057604e400482ab0db63c4c19a914b03d2395c2d28491036607ec05681b08367388c96d804101aa1cd486341398e0e04e402082ab0db600240898333207e0c140d9413985b24b6c7118e570082035414a80ab00920aac36d80090a0e452c2d281e91e260cd415d910f0922030c0d881fb01de04e20fdc33503d2005c11286d31cc1035615586db008200240fd8f130012010418382ab0dca169471192db01aa02947f88f2f03f6395c15d8491014a3f2c059805883f70b6406ac11305561b9471186db0012010418382a905623cbc05080a31f9e092c06a87070666092a0a9c98b15b624048568b2681ab3c4c19a40418b4a044c28386c31f5201041558e231cae1b9407a80d5092a054c0fd9175257a26c48ff850c83f71b94089842f06062d9415880a7061d054e16c85a5014a010415586e50012044c39e80b302a610cc72b80d5092a005c8178059865e01620a9c0b3008201b423540d58082395c2d280d5021b008c08440d5808245d4020842f1cd101062838cab1f52169400481130d86100c1f980410cfa07ec10086db0b1e14a4084920b20fa043405180af10460ac40bc80d5205e082416e815305471e2c71c942082a70bd45f5410d821a054a084c67d0bfe0422100ce070d86044c0208b6703f619f41f9850719563ea42d280090f22384413a88971b221bbca188be883f707ec02083f30806141c65585a50b1e14a40f0867d022604e47518275004a046c38d815083f7010433e86c31ee104e633e822703f6042613a8d908083141c09c907d0212010420181130d86080c75186d90da24e0a09ccfa902120104201850702261b0c10181ff1d461b643728d6b04024e0c2198fd50c5d04261f98e1100820fcc201850702261b0c37285291d4615e408d907d0f6a0a02020c4030a0e32ac3618d0c806b009498693d08013002401a804d0092388a01ac5070d8611146868009888a0f8c2838035023a04240048040821300d408e82c30226141c3618e230a561b94751863f0406362a020c109006a4ecc08e8445022642d49ba83c10272362c01286e5008e010415881e3815e0542084c035023a141c2d2914709c6102c2034035888a0f8c01a85070d8613442d2810901ae0a8c2ce80f7247a4b6c1ea83f30afe009468082032026177c03c80b91ef2049417b82e103c612a22efd01302260a9c0be830c8aff13441518507247a))) (q (ReplayFast.packedGroup 6 0x5a608181e90da61302060c901123e248c06080751215030648f89230bca00ac96b82fb1ec6181a03ac2b71ab901ce56d895300f62902038c071017201d432a807102d2190c31c80c10bee01cc407818520ce083c29c418580e601c431c80c10c8605a403a8b89101901ce719807282d301c40b4864f0fdd05a603a807100e605a436392eb045a34ac31c80c082d31ffc409415582d2198203ac01700e101ce03886430c9e1fe4038864f0c9a18e406087eb02aa01cc03a81b31bee01c400b85f7041e46fc2d786930fde48146c8919f209105560aa807100ea06140f186a30d8e1b1406085bb24361c0c5c086870cb620c20f1c07102aa190c03980750c9e1b3c3fc87eb0c9a1b040d985af054a37dc3f987ef0a920d8480c87f6836701c433c8016830b36dc0aa417d82061b0c9c8415580e202e440a882100e20554399884882ab190c0384077a59615cc91d4071a05e01dc3f38155109e01cc0388daf1106063406b817d214a21ba0bec1fb00ef40bc03b8185102101de0be8b5f205e21e4817807682fb40bc0be887903c6204403bc07300ee3634015886e82fb40bc0be88350366279441e41b3a05e06ca0f1d02f030b0554719884e82fb40bc40f902f110605f4408902f00ee01d40c288931b1e222c1678def10c506168178185107a202c4458b890c6a03020c2d02f02aa213c0398e9082fb40bc0c2417581463bca0aac707103e1fa40aa836102e905560be81550e1201cc03b86eb203216540f1887882fb1b0c437817d03f71f9c03980711c26207a0bec07300ea05f440f81fb1126287c6fb883c83f707ec6f5888a83f705f40aa870900e601dc03a8a07102e21e20bec17d102207ec449881f00e6494c1c4883c83f71ff40aa91650c8e222a0bec33f02ab01cc03b817d0e0e21e40aa81e39b1a21ba0d9c7ff103d0556383807300e21fa47b387e7031605540be870710f21fa47b386c300e601dc03a856f0ada13ec2d185c101aa47f40bc93851c49061696187fc82fb1c1c40f87b302eb1ffc41e41558e0e220a0a9d1b30cfa026a0a4c6cb013504de1928ba6825f408447480e516d504862c88de082130914068cf750e6d01663c784c680ab0c54263404793162e140e48bd88057010400481130d86011c33e8085084200ac2ce8fa900aa016489080d125fa093404982990c964f647108d9081a301640158fa9008e19f43618009010a108428380ff01ee05240128d1904ea3fc202cc1130056011c3618009010a1084283924b26be016407b80251a32480c08440598b3a4c1a02ac1130056167402386c300120214210850700aa0164925935f021a009407b930680b3011c33e802b1f521b0c00480850842044c28380d100b24e7a068c0ff01ee052409c802480b30154089802b0b3a011c3618009010a1084020824d0c963abc78080d105e64d7413a908880ab00ac361850715720b3c3f18d0c8057011c02c8ae300aa002402086c3010a10842fb8695112e0094068935f279e19f465380c7005604dc7bf402b804a1b0c015917480b3044c02386c300120214210850717b6054c0908059025e362a0a9c085008e015400480410d86108428381ed24621ef42f887bf1e0104be7b485ff0b59016602a86c30012011c04284210cfa0104089850724624ab402c402b9fd200ac54f412180120104023902f010a1b0c21081211e0219f408985071c464ab43d282f2824317c42fb800a80ab010481780470012021400d801905e6015206ac047010a19f402081130e063c1c9d780d508e2339206ac6c30012011c0428421008219f40898703275e3c1c06a91c119c9035606a8047022619f43818f07275e04340208491004a048428386c30de6530c06693668243217c67240d582261c0c817800905b202468d1877c810b011c13b8b890082002408985070d8602142cd8f070f4e477c3b78f6925124cc421b8fe917721bc40488544810b011c0428041205e2e24405800a8123480444282f1024102163618507008e234c7b480850b1e4d7c7f68756810b011c13b80410226141c04286db0a5a14ac4ce8d93252a1ae41e1809c810b09dc33e91a70ce61bcc7ed8015266501661ce80d4808f40bc011c0170012141c36180231f52011c6c088690fc627647b48488808f008c7d4859d1d9e01040048507008e0cd402c80b1010a2b3c24a843f0a3604ec054805d9bfe33d40978f1480b3008c767804100ba13e404882cf00b101760118fa90012011c19a859d1d9e01040428acf092a017421f8f111f7e072c6098c0108fa2f62048cecf0082141c36184f91cf23eac8698ab901ee34640be83f706aa417202cc0b30046011c7d48ecf008200240428acf066a016473140859f52002428386830126243c85c40598d4a0cd424a8f111f7e3f340e58aa4808f008c2ce8041223e264a011c091010a03ec76780410012141c36180231fd2016402380b301560cbc8828acf0002017467a82550ac5011e048804700b23b3c0aa818502a6010437284b71c0e04f405a41538122011c042802302a605547f48d01092a05d408991c6830b024404280231fd2011c680849502aa05d40a981130a0e14ac37291c682eb008c0a9811b004a044c34087df07f60c0c1568f011c4614ec22f91e482ab024402380850046054c7f480410a0e1b0c2a0815507824c348f684151aa6) (q (ReplayFast.packedGroup 6 0x2540528495003637246dd827d050a370a0c3c075117e04bc0688b5f044a0504451890113a2452a03ac0c111de01d40c380410d49061e2ca819080eb2d7c48881411146060406088ef048a242c7628075123e3dd431991ef05ee2df446c82dd07aa0e1c9288e7b1cca407c7c1407592160344480812f124601d4122414196be0344480812f1246030447789110282242c27e8f490b46291a0a0c12f01a208940a0890122960f54201823b0e5d05060a08fad018223bc0978923048a061c0fc815b02e21cdc92988bf05b23b1c7cd41f99b2e061e09780c111de077c2cc836901a2240411281870e1e068a0c3c141018223bc0ef815b025e03441128911018223bc384856d0b4607e20a0c14101ae247c068890112160f940c380d10282488409784930e91061e5be89108283030483988ee81a3060406088ef025e09140688187117e050448f88bd03f5050606088ef01a20da43848140830f1a0c69840d18b2e060406088ef0e120914068822d0c660d84990891f04660d2c5da8103030d08ce097822d0c660304477836126420914451870925ae1a941fe835f121508b60688f750489061e15b8c3e83030304477822d0302035c119818701261f3a0c3c0c111de1c24116836704663d0c0c080d7025e248c0c3891f04123b1448991828467061c48f812f124608247b683d5120235748a5890a845b061c11141fb889e1cda0c3c209048a105c122818703021b04104812f018223bc1b0932103f6183430482f51c720b7446c83871cf61c644008a7103ee3e6c9b885512096073c64841fb818223bc3b091110b2a3b120c3c1810d820304477868122222984762418184120bec1224173858e0ae2097c12f123e09140b98ea50e6d05ce097891f018223bc265812d02e504be06088ef048a180c381812f030e23640c086330712469c96b8e388303061c46c812f1146030447787030f2e1a545c086f706de07ec0c0890083f71e5c06088ef0e061a5437b836f048a3a6c58641818b4609140c085b91231060627585cb1eea06043bd41878182061c477412f818223bc0978187a78a1e5a0b9c0e30c7a22da097c173117e04bc39b82451f1215420b9c3330182188c477412f818223bc38183890c6a342c07140d181ae429476240c1818205cc48f40c1825e03040688109048a04bc06082cf1146034417d82090d021b041b1892d185e2462068c2cf01ae0eac76240c1825e1a0406889230182091411290d501c61544813865106de23ec89f926321b2082410e83f505f644e4762412f81a2248c12288bf025e1cdc74e88b6825f22fc1698245072204bc5de82fb051a0dbc12f916d05260bd40c381fa825f06cc12240d1818209141c8812f12020344319822d000a46fc10482f505ba198445f82d3177a3cb44a5836f04be1394451422d818204bc0688633048a05cc48f822d237e22d4104855105ea38e432882dd11b223ec33085fb252d08b62fb8f7f237e03bc04e820904be3cb445f41fb9146061616e84e481a30914068891f056e4082097c245025e1cdc8108185114604bc39b80c1122209141c881fb0da63be47d989c7121507ee0978737030a228c12283910e0207ec960836d25ae293448541fb825e1cdc0c288a3048a4b04015890a830b06147a9812f0f8106160978737048a061496b9020830b04bc0688736825f04bc1b2859f0cf603044888185121607ec11688bf0126434c3a782c724ba4982116cf2906de0d6c1ab815b0d7219d46c641fb818204bc1b2825f04ee22fc169828d1e52082496b836f04e210341fc8bca830b04bc0c28ac7123d0616097859f048a00ac45f82d323ce18d4426825f0d22038a097c18501c604bc31a891e825f04bc48585f114010616097890b02e62c5448f41738c8e22da097c8a3048a04bc48f8e17117e05bea2591bd06bd04be12280eb11ad03060b787a70182247c0b7859102e608b4485812f0c6609140fd88a328961ab481a4173825e18cc5af88690056061445f416f825e18cc060891f0d8209140b7817304660f5c16e82f701ae2a3c57542339382228c2c7890116be2464877815b00564a4c45f417382de2d7c0978633072208cc0b989c102d30cdc0b44233848a2d7c0b7812f0c66030448f82dd05d20bdc17a88d901ae3b14104823f097e281a0b7cb5f025e18cc060891f072217c40b7817305d20cd4434816882e7030448f86c107ad05be09786330182247c33c85f10d82163c2848c9902e6163c8ee8ba9057504be060891f048a04bc2be816e825f09140978f7482df2d7c48c858f15d60f5420184090e5e24043ab84e708ea1292097c0c1123e0914762812f059e22fc0b789231d5622da0b7c2cf0cfe0ce42f8848d02de367c42a422d96be153c35791b700c64482097c12f1371078e59886a0825f030448f80d19d4a0912060c24503c62404060890b07ca48e406b8ec501a20adc09740d18b260d9439140c18182180c122802b10d24b5c20b40c19146163c0f18b5f1232091430180c11c6e37942ae80d71a2e47d406381cf110a03420f1c2450b22078c284884d005622fa0f1c1e30f4e248a0f1c603048a19540f181fb0e6e0fd4084820925ae080606b812a83f72d7c12289e5017e393446c41e3848a2d7c485839111461b4c76281691c2e06240848335250a22fa0d9c20d116d06161c886d322d9) (ReplayFast.packedGroup 6 0x57a1c7c0b105710d2e77b8dd4862b0e2434e43138dca2eba187c0a7258d0c1e2ea8908849b16ec38187b3002e2dbc7e58209049a2e04151424d8d821c0c6db87b3284e1abc2dd8ad1049a419c87888f307ad09369b9824c860b530c42f43018e06143c2dd94270f6636dc85383010be21a5a180c6c11cce14fa176ce3920422c1a172c6810be250bc13b80ef104e3902164c36517950b16793902f17210b0e10790488577087410342b78aa602ea13ac21f20cd013e5ff804e84cf056c96642638626436212ac0a904c5094e3618f690e2a3e8c297424f8cfe47e2029c05315ce093c57382532026097c133425384aa2b9a029c0531722094c05d81871329094e19f836f00a63ca45c8405384a609d48d0805301c509d65738253287e2ccc16f833f06de19245b5900f17f5094e141825304ea05de1b0930107121ecc05f807582ee49e403a427595ce0a0c51382679cfe285a129cae704a609565b58f89142d094e5738193049f2ccc9618a16849b1ecc4df424b8d82453a11fc93d12a625bc4d48a55127508ee7c6934905e501c6038907a847301c4823422d80e21f0a115c07120050896038871084371a7c63c414f8b5e08345664127824e053c01d4211993604420a0c4eb028107ee275817283e313ac41991bf0d0e08242b341cfa49246fa0dbc20d234906ce1708f94819701ec8fb4065a05e06cc0658065039e08440f881b703f6202c00b41f183e206ca0fdc64f054a07ec50c4211a05e06dc8338239002e193c31c81571439073e0658065039e084432180b9002e352c10d42118c86084210dc639180508460158bfd17ca152479a80b9166d07ee506924d1265073e0e781b303e2190c50d41f183e2419a0e7c0bd002d04262118fca80cb032c0d9902f177601940848b6d2422073a0b9c5cb037a05cc35041cf839e30041b3899903f6437c77185a3005600ec1808fb683f7266459d82df1442261c31e82f523de3014071820928922f9a0e7c79916760b7c0e78be7289622244cc41cf8b2a2022084d02f036640841048a210c7a084407190f9180902f61c48a1f273101968178bbb019606cc05e867d1442191c602810924c60192084ca210c8e3014084820917ce40845b6880b06be2662084d1bf039d02f68178bbb019606cc0e7807118122e5c43b82830c060424071932b04be07ec5b690d506c64b2459d82df1c7218f485490c5006e07bc10d80bd077e0e920fdcb970212038c604932b04be1a2434086c105c2408417b8209044a0b3c0fd8bd2844b035c4cc92c1138a2f9a0fdc36b148a0aa44908c0082131a0498c913f21b2450c5108be704120b541af9021072a26645b6836f2271032e81780cb03f6089453d8b970456042411d822d14fe2ac211dca7b05a64cd412f91bf04120a32119c5f1116a2a5c8844109846604240714233972e29ec34a897d045b29ec60080bf030e2662115d02f01350896065902f036e026c00b8e1b114e0ffc88441fba05e06cc04d81fb20ce29ec5b683d9204107ee10481f120422db20f8ce530c9e27820dbc64f0ab5032e0d9902f036e2eec67281f101962d720f8c1b319ca1b048178bbb03f21ccc58b41b7836e07c400b864f0c7204b450e41f18d8229ec51081f103f22db474e8c09025a01920fcc79915f63dea0f8ca2114f64b0c59d41b7836e073e5108647180906de32180170c72300c38186951a564f3c37b843107123d1a0d9d02f15de193c4e14195a2ee12420c3c1c922d90606143828b1d1d04be00286370f2e187208ac9cb04223062084c63d1441034631e89e6819349c44e640c196be303a05bc17f037a0444051822b00f6065203ac17902ee006405b403b818223bc064812f007601d42c786c30f661d5c6db9177092501d603a891901922404097803b044a1f341ea8dbf00464b6c0e740c9807605ac06088ef0076166c3618de125ae0914352811505f5025e1ea8b7c8077091404b8ec50076247c15b82fa8077032424d80971d8a228c06880751216246412287e10c0601c491c82fb28960eec01d86ad03e20b9481a854707d5032604b8ec501a204bc06088ef044a1ecc0844097812e04bc4918075017e4c5439b8245018223bc1b480d108ea242c6fb815b2656038c0c0859f20d624442b28187037a06844868b930186032483e854e830f091403a812f1246025c05f8737262a24646fb80d108ea056c0c0859f20d624442b2932b01c60fa42e44181848a01d40978923012e02fc39b93151bee056c0688475289a089204bc0c111de03440978097059e44d41124141a042096435040978282024c2cf80d108ea1d2c20081bd012e136c03a89190b9a0fa4002414180ea247c14180c111de0da40688475121604bc49182451202508c11283e50b2605040c086330a1e23da0c0c0d108ea09146fb815b20d505062f2817f08ea097c32b81b70e6e099c30384ab042e08447bb86a081a3050412f80d1121604bc4918245030247544514181825e248c12f865d018223bc343886b036105061228141059201d448c80c111de03440a0820906ce1a04157807903020b3c6df89008303242c12288a31d8a512c7098f7505ba056c7b98632828303044778245204218cc73d8a3481a322fc12281b3048a105c097824500ea02fc2d34075825e0604068814116be089403a88bf039e061c7628103032a))))) (q (q (q (ReplayFast.packedGroup 6 0x3140a9864315c22d0457c41ab897a45ac1ea918100c9067e1c6831a818b02e43658015000a054c08680c5065e3bd40009017033e0ecc4dd8f35037e25520cfd0670412408400a8153202e2cac36740c5833e09e407792b302a64ef42f880c4833f17c433c86c1033e03bc10783d083530d6c90088ba833f09dc33c85f10586419a0a9c0b9002e054c33c91f082a7339400b80b90d9600140a941958b3e02247da81a2828f0bbc556410d821a051c00b80050d96026c33c85f10d820d9445a91bf041e223c453904906ba49943a89108828f005c4058b891455043605c8643021a164c0a381a9033e0654367419f802e426c0cf91b6835316ec0864147821a005c2f88679028e06a42468d9f237d06a608680b9002e17c433c814720ce367c00286c103524ef47b441a99ae6088417986bd0af6160424b8752828f005c13a9067043a16ec46e410d835202e400b8147059e04341208d2b002a405c83382091e661e6a0d4c1470172190c00b81950d9e1b1c84d8b05166e042c4844195802a22ca0a3c6cb000a026c00a8195028e02e400b85f10d8222d48df8b831f8e470454b81b0832b02e400b85f10d82419c70d83071f8e2e0c8e08a971e6a193443341578cf21b04809827906ca4b2c0b682e9071a167c9b4947b01123ed41a592611e320b220a3c54d056d04463268064802b27e400a410989ea43b200ace590212005400b81110be219e47e582091c3618e40ab83d5147e2b5c25189508223190c7e58209000a28f455e894f15aa0b4c4a5401582221e64084801716be1b2c2dc91a1002a051c4538780828f2d7c0028017028e153403285b90e163f6c00a91a11f960824365819502060cd40d480eb1dfa37442b28dca835338e444c41958a9a3f2c104831106be260a0a3c9c91f9504467e5820902122d7c7e38017234206a48108b72821302e408480050d96005c6a593828213005c33e85f1049600143658701065e352c83386c116be031470d847b05ca06546c98179053a0a7c69f8b670ba21d4a082c5990e7501a603482b8816f01a490640b593b6073c51940a383562d3a034c1e10c920094034802b02ed01a63838005071200940de87031c3e47f42d180a3041602d40348104816b172426389a101764ce481a40a3804a48440bb40258e0e0784002803b004a1c0c34a86f707122e040f385a3000a076c09181bd0146509c08840a3837a509c99689a1013e30047d983b2813f0b2c263405792a63dd44b740258e0e4e0c38381e7004a13e40028acf03c2015c0ed800501aa377a02bc5f10cf2083c8df86c1111e0f5c0e8402583ce001405481e103b602bc051802510d64cd477a80b50666015c04f87af1f8d015e33c83670562035402b40b590820e8c36a40258162028c05781db03c2079c33c8703004a0d9c265901b056233ec05a83ad0da2018c19940b5a23e06f400283a30daa015c2c784030421015e88f83010b41009633c86c1004a015c1cf409fa65e0c7a02bc5f10cf21b0444788a70d7a15d411940258be219e43608025244e223c4b688a6804b079c03181e103b6383400280e3015e0ccc3d79091056a16eca2080b6800b00940f380050212447c012809f043a015c0a382411a560424002911f004a027c05a8fdd05b20c3c9d54147a87e009202bc0b500ae0424002911f004a16543dc8681049a0d841c59131078a1b042f888b51c82364c11d8304816b0424381838905b2449202bc02503ce00940a381090e060d9c16c83b4804b001408480250d0202e400b91f100ae42ba012c10905b200148338109000a447c126823d004a02d415685a124d612d445a42ad81aa042205ac02502120d9c002821d0d020cc488f824d05020ab404580d50b4100960028109043a1a04198802505022472012c0050e0604249b986cb01720d9c11e83b50666087c10e868106621b0412685f1010e02d427c944f032a0e3c01290d106050e3e4ba8746847b076c002810906ce1a0405c823d223e093470d80171a56182c85780c5054a16821b0c0b9000a042488f870306ce1b2c1b091a321210d8616c8108866302e408486cb0faa0a8e07d83328213042400b41bfa49a2c22084c005025a17c4062810883631b2c32783b682130934084800520ce3f1c7dd91c1002d045e3608d730a0e3da41e693770a5d042600290670c92042405f85f10cf2093410781d08213001483386490e060e2437b91fd0faa1b040fc8361049a1b2c347887126023e2c35d82f10cf2439c2d0937706663eec49f40c5952e42ba002c005002d004687981a2800b02e40028369049a1b2c38180110b3e19ec7a78f4d075e0ccc0ed8f99011248948c280c50e4236cc1c481bf15a6140c16485410cd61a540598b8b1eb23d7a03ac0a700e900468f9801700220e24002824d100a04340d881d71f96042469b8087022d06c605c80050d9606c2008c0050e060a8c16c80108547076c0024109a38a3f2a03ac36921e64e32002c0b9000a47cc67280170cf646cc5154005800a339403a806d03c20b64279926a80eb3f2c1048ce5002e19f48d982a2800b005c03a8703000a1a542fb941d0835001632186cb000a50845a290ad066101d6126870306c20e240848a2b0dee1a5403a930082130e2416c83610e060ec412680a30eaa0e3c08480fb0faa1b2c26a915084171c0c105415fa506) (q (ReplayFast.packedGroup 6 0x53c36086bf021904be05080288193054c0a7804d0052014436086bf0d6605140a58c3f188209645178605282a3112052c05118fa31b41c98c50809b013405280c900da00a2064cc7b00521b0435f86c30d66514c9b580c320fa04ba052c077014a31d42248c7a814b01dc0528c7308a631ea052c0290d821b0c827404d80a2319410d84f702a500b600a80c880534f8c05286c10d7e4e0c028802d184600a4635845d00ee186434c8c6f0c52319c236845d00a201346298d13099241e2016c619005204e434d869f190e18a463f844d00ee11b4016804d809a41fa016c25d00a21b0437186bf0dbe316c0168d051906501c61d82b10516462c0cc413980521a7c615402982a600a49f2846e823f18d43bb40618a3a3dd2014c02902a611849f3402983b6047c0f3813902a61184105806118ae30c4014821080c31b7c02886e305621b04361908508721afc01680610e3e40341088c37051642340bf94571f961d6c62342118d821afc0c28d0e841704e402886c10d7e319c629825b005a061468241db823e079c09c815308c210e4028849b0972076c6338c5304b618aa0edc25d03b6315c61880290c41076e01680610e3a1c7c3d6900d1ff230dc68784cf077a186430d848725fe30f208fc1e702a610e409c8051023e126c25684b918b231a40ed8c38823f029c36086c3210a079c09c81530872014437186bf0dbe0ac410594571f9608446298c331882350c039811f0eb5084609c8fcb0dbe014437182b10d821afc10881991861084612e81391f961afc7e8420b80a205fc1058c5918d230e412c85e920824232105c6e10d821b8c36183c30f3e08420f3c1390dc21b0437186c303ce30a41e19407095a1e7c10582118162069a0f3c0a703ce054c2308c27027230840288c2308721b0435f8c1d041605fc846872d200206149bf420b984201446118c1d05161b7c37182b10d821b0c84286bf28ae3f2c3ad8c1e83cf054c2308c27077a133c09c8c2100a2308c21c849b097230747fc872d0e5240043d68e9926fe121c616861925fd018612b806083b7095c6c48ff8827304e436086bf2706054c219846e83a3187c07141858c324e0a09cc04d00a21b0437186c30dbe088c5b28cb3083212e409c41839c72276a08fc2152805029636086b10d7e432c4c9405180a20b6402886c10d7e088c0a7819918aa0e841d486c104461afc0cc8c4d00a24f8c16386e10dc61b5c19f87551c3e1a540528177186200440bc823f0306312a028c051023e061436f86e327c61ac435980a50e7a18b40a986f324b5014608f81850dbe1b8c14186bf065e4f8c36b8c710dee387c05780b30d2a313c05580a518f206b4612873d186a0144000815300520b042198ee118ee0d2423541858d7e0cbc36086c30446315400a8198823f02bc9f186c10d7e026c05980a501560a0c4c986190d7e1b0c359843908664ec419b8d6728b6313c63c8c75099210ec3ca842b18e631243d1811f201a2d1c4438c4282a71afc3608992829f1b0c00a410d833230fa042c34b052d01de817855b0c9e2b34672810d010a2614360807706d61a040a78b61204208245228acf1d4a26e45e48bab17762f5c8bc90d507aa3994071414f810a261403b868106d61b040868bab10162f240a78bd721aa038c2f78153148a2f020a9c7cd07aa4dba0a7c08510d2261203bc07709de298c0a98085130a01dc5bf90211e520a345b0836f04be061417a410d810a261403b8b7f021a2d8467282cf14c613bc794916d06de06f40a780d705f6054e106855a829f0d942cf81a7034244a403c816d068a0a4c12f8209276e198a086c085130a3394167810d14c50216042815317824b047678bb6810b2d840428b1f029e298c1b1921325922f2412f81d12656038a0e8c17f16c233940428b1f029e298c940838d06c64b249098bc903a209cc12f82e91aa64abc5db80eb23a5074636086870d121bf407185ef07bd053e0428b1f02fe01dc5bf8283030e2f0467286c1029e06c6380838d090a48ea0a7c6e7036201dc5bf8ce505a6053c30b835f12962edc2048baa8363082403b835f176e2dfc67282d3129605ac5d54085810a298c0d886e7249201dc5bf818717820b7ca258bb719ca04a48218bab07aa493c8df8b5f17ad06c603b8b7f010a298c0c38bc105be512c5db84ef19ca05fc0d8820902522eac03d8395051e0dbc12f8b5f15520d6a0d8c07716fe33940c38bc11296230c5d5415380ee2dfc4c8855a821b3e242ad4077821a2d8403b8a63159a3e242d7410d80ee298c5668153021a2c7a0a9c07714c62b3473d825f1cfe16ba03bcacd02a6261403b8b61258203545db407782a60d9c6728703223e0e2436081b1163e0ba4928886b21be01dc9b085dd20b20ee20d8cacd02a62614042d1ef010a2eda0a9cce503622d8456681531792064c0e78b1e82a706c45b081530caa02fc167868103a206c43d98b6083a319540d88b6117762f5c7b3885709fa2eda0d8cacd0b5e06c46728681037f40841048d3083633e24531415382a6459467241539792054c5b08599159a339488f85af1d3a298a0a9c3890b5e3e6c3cc8b1f159a4b0c16c8a62821b4b0c2ad40c5802a40bc5fa4015802e054c0628643002a28443208bf0802b031400a8643036204340a981bf1346190449b41bfa49a288a0d8c015098e) (ReplayFast.packedGroup 6 0x63657e8b7505c206fc0608121134a0634a258bf4837f2dd40df89a515fa00ac0f0d2c117e906fe0328b7515fa1c0c11e8bdd09d606fc60c8fcd094e01e40158bf505c603c49a685a3123e056c5aa81e127720b2612f891c837f2dd457e867d037d075e1cb836f0312063c0ad92b1222a2a1a060c0c117422bf42c9886916ea0b8416481d705ee40841b780d7041212fc70f422783b6089a0ebc2e1072a40841cb81bd06822b14142836b150d030606081d684d33ea413441d78746075c2c982ac83af164c57e8bdd0752075c1d28b7483af164c0eb839d181e0da43818a2f0282430c56243a980762bf40158bf501ca091c2c983a582e225221d1c229073f0b245ba426797ba158460c8fcd1e7e099c25340c18b7a03021cec3150b7a0304533417580562fd203acbf50b7a030419c839d1742019438080750b4605d203ac1df0b3201d4401417583be16647c0815b02ea4e321cec39121662bf45d085990b6e2e847948a86871f2aec81042e389c22fd2164cafd2726408214fc685058506365ee833902fe063414f84751c890a7e57e87cd07aa15f4575418d97ba13ac0328161031a435c14f418d87aa063403d829f80562a1a0c6cf61031909a65438afd0b7a09a44d2822916ea0b849718a2e84d32bf45fa85bd02fe03ac1348ea903f61c0c5ba838300ca1e9c2dd8c1917622d52134cbf515fa03ac543818902b609a40fd8b75070633ac0324269830e2e82123cf7516e908be48f8269134a0b8484e8bf50b3a2c4a114c131017d07ee57e8a8703f22d249618a2e826304c40fd8a8682632e24043921323c6038c1238b49065e04c451741fb8452192438191fd0712303c37b82970b461a1c0fd8bdc84532e841b28afd04524b2c5a48f2921520dbc06b916d06b606f412f8a77033908a65d0822915fa056c14f8bdd09d60a245ba82e304be09dc1a98355150e08bc8b68833068a0b240de81cb0d0e01e448f80f91fcd0b8e1b28afd25922d2471c820905c62a1c794883306de305c34383570db22a52171c08709d10a262758655204237dc7ba9303006e097c15e8c170db24f6407182890c7a066a144c25f051220cc25386871e450a7e0d48ba115fa0a7c5ba82e107390a7e114836502da0b8c543916d1e5206f40e5836f123e3c6416484dd0a220a7c3b742e395fa39349098b4883532e8411485bd15fa26947548187150e00ac5fa82e30352387c2dd850f0db61614196c15b131906a64d28afd00562fd4075811300ca054c13b8d5903523812171c9a51742194c114cafd181e3b3c19f870117ea0dbc7948a87020a2694a2592c106be0b746c28b74818b2e840628c0f067e16e427b836f0659031657e838f169208a45ee80c50d561ab416e82e116ea0e3417189e5261e4b8403242e3974216f44d28ea9030e0e6c3d48a8712d2196a114c5bd17422bf424d85a517ea08a44d28ea9289603ac1af899107360b8c3b591f484532bf45d085a517ea2a4c48f838f16921eac2de8655073a0b74170822916ea40ec05f439d85ee0bd406b82091c62026a1c7c5bd0caa2e8457e82df018a16945fa944b134a393405f8db4818b2e8457e82f701ae0e3c062802b0a0e2a1c28d818713490e3e5ee8afd05ee035c2758655289626944dc8065254e3f349a6917901c636fc0ad83d5086601e423480b103390d8600480c486971a0c2cd82e901260214014840b17710d26340836305d2087413990972615080e049820323c60c7404742038d06165c1014231846211ac03b431f863e4d2499f4201a0423dd41048200868f2d7c032402980520d2a198c02925a106c601481b0863f00a420941058052041218dc02922ed0486014812083f300a40fc431980521c52187c0290f6d0c1e0148420860b00a41ef42d780520b5a181c0290e750c06014928685e700a45b342ef805243fa172c0290c4d0b2e0149032858700a452242c180520d1a15cc02922210ade0148f7a856b00a4617422f805208ba156c0291bc10a960148966853f00a4553429d8052250214bc0290fd90a2e0148cfe84f700a4670427580522c8212ec02928f5096e014905884b300a47cf40d98052036212bc02923d909360149264848300a49c7423f80522e0a11ec0291ea108ee01492fa846700a45324229805247ea110c02910b1086e01492b4842300a468d420b80523d2a101c0291edd07fe01481fe83ef00a410141f580520f2a0f3c0291ee1076e0148f6883a300a42e9415980521baa0aac0290d79054e4d28ea91f662dd2042c02905d202fc04989e50109053e1748154829b1644032414b80524a2484c403f807e01da0a4c63b00ed04e62aa80768223403411c4065822240bc032412f8c060522086c1c5072e0564a2340c9805209ea052c65100ed019603286511441014632682a500ed005e00b8a2b002a34ac02886e50cf619f47e581f50a0e08a2028c2fd002e47c4515404d8be2257c2f985f5081e14d2003c24b000d00fe31d864d01c500a601486df0dc601343608223007e32cc0fb9412809b03240a7804d0052014436086e30d7e1b0c36f812f027231b462e810d04b2285c4e6819901ca0aa401d936d16a2053419280a513e504e65e280c8825f03240a9802908ca2f140288c6d0d3e3212086cc610d621afc640862f03a1032601486e10dc61b0c06483190dbe0144371812f0562))) (q (ReplayFast.packedGroup 6 0x149164413800a49f2206c00524dd102e002941e880f001479b4401800a27c21fec005159d0fe60028a2687ef001446343f5800a3c821f5c0051d890a46002829087d300149ac43e7800a292a1f1c00510390f8600287e487bf00142af43dd800a2d621ecc00517390f5e0028bd087a3001459343cd800a29a21e5c00515b50f160028b84878300145ec43bf800a21821dec00512750eee002898a877300144d043b7800a24f21dac00515810ebe0028ab2875b001455043ab800a2b9a1d4c00516210e960028b3287470014514439f800a29d21cec00515050dfe0028a5686c300145a1432d800a2d8a18ac00514a50b960028b0a85c700145b542cb800a2942145c00512f50a26002896e84f700144f34277800a282a134c0051481096e00289b6849b00144a9418d800a2732085c00513e5035600289da811b00144b04067800a285a027c00510d901160028067174a023406a8b7902ee0014085803b031a019c5d280d516f21f540468c13009e26a4199863121ba011403b410b800a019c5d280d501f62de206ac00500ce2e944e5824d169e042c06a92c515150936002824d0076272c0338ba51dc60d9c13d424d800a272c170804f215626a208ac31b09250236767800500ce2e94085864916f1019e00289cb011a04541c682e904b6444c0ad804f1352093460981c900ce26345fd425b800a013c4d4824d1826061c545424d822a1e6404641f3871a2ac43808b5f05d2444c0f98f3904b63c2208ac0051396013c4d48b4f00ce47bc5fd4067800a3b3c0338c12811b00140468115182502360028b791396013c4d4808d00cf00140338005009e061c4d44115800a2de4767810b800a272c02789a9011b4b045fd404f800a04545d289cb011a2de4170824d05ea20e4027810a822b0014519800504d2272c0468b792042082408a86811a6109a6002808d051100462cc8b5f058600440448684811b023438082690ab20632134c00504d22e945458a7f067e0232134c649011b0014046828b17c2304c2758269174a0e248fe86f702e7168c343817284d30014609808d05162f842758c17241102360028c13017e272c381818d174a013c1678b4f17c20b7c27582f705ea035c104802b17f6427401d808d037a44ac519408d8db600342d48079011a12ac3ef8aae831b001403a80051e79013e1348065009e0632134c005139627945bc826906de09ec0028b7916be304c4e582cf17c216ec37e8687028228ca0c6c00505960b3c5f0836b05062de413b826906e6304c30189cb05c213ac17a8f75006e035c0c682cd1bee066c328806300ed0b361b5815b034a109c03c81bd1b7e159499642cb800a0a265bc89cb04f72a2c7c48a3284ef0014380855912fa2a2a033c0231515013e00289e500ca0d94965815b05d20e344e5833f182602fc18e800917f62a4c7c0803b0b4604748b393530df20b9436d806703aa245c02742698672272c126c00516f23ca41cb8a8b037a0dac39386e5158907fe527806482971424032411185d2055205cc59d0a0e122c0a581ff11010146088807e800b193c002401782aa02748268363013a09dc12640158012026a002c0b9000a014400a4005800a005c4eb4267a8760192123c67d1d45001600a802b000908e63a782730d6903e607c895a845f167c0b68171232908a62cd929c825f0da42cf82ca800b0014097421b88ea07ee2c1806483bb0b3498d40cb96be16640ee84f50195075e112877e837f03fc9cf41a9815e4c4a0bad41912a5054e1ee807682632904606895315b60f9c5e7410b822a28ca062cfdf0471030679b8f3d269a3d5205ec391013501d606080c500762bf403a89a501c202f45d081c503ae01d4062803b15fa2694070824681832bf403a89a5018a00ec8568b4880eb01d405e809a80eb031401d8afd00ea303c549817480eb01d45ba813101820194062803b15fa1c04064802b1f9a2fd417188fd0b4648ec5a440cb81120dfc008407581963b3c03a40cb818a303c57e80c1045e0192062c0c51f5202f40a98ea9134a03140858bdd181e2e8457e80cb005634045438fcd03c23d8c92740cb817a06a2062c153017a2bf45fa80cb018a269475480eb131a3dd40ad8b75250247bc5a440c597ea042c5ee8153181e02f40608065037e2dd40988c1907c2031403b41bf817a054c0858bdd17ea2bf45d080c100ca303c27e80cb06d613ac7ba80d7031a099c144815b084e06940de8079120e0184255418d8dca1b6c60b87268197054c06583a31349032e57e810b17ba054c60780bd1742032c543415393f226947678afd037e2dd45fa80eb21521e645a4410b9cb2042c060859102a616942848e570a164e743b188192372086c21b415397ea02f40608ea9134a164457e832d236d042e05e8afd174201940a9818d026208a41b285ed1c9a0dbc5a4831d06c24b2c004810b02da023c5ad418d831a269457e8bf501d602f40d48c19150203145ad41e1a56247d20c6c0bd1d52269457e8ba10b3600ac7038a8701ae20a20a9c065017a2bf45ba818d134a3aa40a98ef901ae355c5fa418d96ea2bf41008269181d02f605e839f03f602f60c687b30e06063418a8065017a303c1b38afd00562fd427e80f110ae247c7e68ee304f62d248f789a4831b2bf45ba818d181e0e744d281bf0afa42920dfc1e115f9) (q (ReplayFast.packedGroup 6 0x1d346458da70a3a348c1a38161047e0b4469e83a100be2afc6a090151a8e0dec1be84770455138e0f2916101ae4304946874d1a7d137e8bf91610e0e00b42688423049a3e2414444d18e0e4584268811489bb3bec02244d181d61c1c8bf9161005a0fac0f2870909a2082400280750d02135e89f84d58c7a038a268c3eb204238e4144823703d512460a9851e840b45fc8b08491040a1336052802d805a0ef2248d17f22c21c1c1f5443f87560e7c106806688530f2c07083ba883f3c5c2b28e2e85af05240528a2512721544265922a8567191c1d1426788ca0bd2122c40314b508660ae83b521be0eb41a3824d236a0e2477483ae82bb04541348f2902ba0dbc8da41ab8e021a1c53f86fa82bb0454134824d098e072410c4115849a04541da81ab04ce05743808b8101c646d41b78429048a0c440a44267827e0f2c1268115076a168c25b85b9098d06ae1268115076a04fc1e589cb0356008c1d781611d224d3424841ab849a04541da834702bb06ac2634115827e008c381841f02ba052c22982d704ce437c08a426788a6052c26f852b25e212f208ac11503f505761e58347098e13ac381839100460ebc12683e30756118490d90df0df21a1c1d6836f0d420b9c3bd83410566056c0ae843f1396099c03a89431aba48bc32384790f09099e34093dd04cd10fe86f83ad0e062e04071870300460ebc37c836f09a1107e09f83cb00460ebc1268161087e13342ca83ab269a272c89e83ad00460ebc01283670e060b6420f83b089a31b240c644cf81ba0c6e18d8abe899b008c1d781610e060b5c4e5802b07964d341d5443f80460ebc12681610e0604fc1e5802b098a0eac16b919a827f008c1d7824d0d0604fc3818367055a1d140a683ab02c23e042d190df0df20eb420fc36f0ef504fe20f824d027e131a21cc3f108c2019220fc6830b2e10fa02fc43900bd0f7e21c83de80ef107c03b4443888601da220c44100ed112e225807688ab115403b405b80b601da265c4ed00ed116e22d80768993151c03b44c58ac2168224ac561092905e62b0817882f715840bd40658b0a0192260c58700c912f62c480648973162c032448f891e019225ac57700c912b62b98064895315c4032417182e20192251c51500c9126628b806488d7164c03244538b1e0192208c58d00c90fc6287806483e7484c0f943498326454a175c01b267d012e02582ea85770aec1a441778c9205da127c59b049d0cae1b28452846b0a0c11a4173950a1042090c6b712d5022e01d91370ff5008e1b18023056a131c0458121076a05cc12681ab839244ac0c6417390d2022e1b18023056a128c254808b228205cc81d84f310ea0fc424c417386c6008c15a84c709520eac045913701f6093409fc3b503920f9c1cd408b80ca12a41d584fd06c6008c15a84c7094604fc126817309b613b403b832b076a374c28f85210b460f541f5808b08ea3df46c6846b0a8614f40ad806b02360f3c01a408b89b61a0c04581aa865747f407d85a31f6e00ea0b9c24d06c6008c15a84c7221a0ed4974817323f904fe03284a907560d8c01182b5098e128c2cf82ad076a04fc3a18ae4827f019427e82cf00ea1914049859f0d06126c14184751efa0cac2b487fb0b9a168c01d81bd0a8639e409f813d19ed0cae26d87430989008e25184ad00ea0cac26384b500460f2c022806509d6102c8bc44b5896a0cac26383cb005621a41d5824d1d02478403b44b783924cb225ac4ad02490cae1e584a3008a2d7c032847d095a0cac03a44ad86ea0632254c02309472e24250c48701c512461d580090759098e3408263214d12362f7811086eb18f42d880e2843340f40c6403386ea00cc9938076806700cc10c812486eb00cc14185d480a30b440c64033875e0114246868700661c0c43586f7075a0dbc173900e80671234022868d0d160a0c20b83af098e126c1f183b505a60a3414780331e52061c1ba8050891b0a0c20b8045075e12441da8a4300ea19fc2464491898e1c0c521807509224a440718b55240a168c03b91411f61124652180750b4a01dc58a9326891b0b4c32d85e12639122627583ca890f18f40c644858d2a4ba223dc0550876131a239c0751712047a238c3e9132200b2236c20d07450a1e14383c483c342a41e8404787960f041dd83c5008e0782143c3c107760a16741928083030a1c0c08d71050a35ea0c0c1811da911a60cc860688cb0b8416f82e4836706cc12d44618b76019222fc053073d0bb617683ca850f3a3c6b082871d2d117685482ca8447088c0cc83371d410ad634182b488af0e541e2445385e243f2227d247005d11360238397078911261b184d6888b0f5c1e58a93078110fe08980d882eb047421992350bf60a92002c00502e910ee00293fe8263001409840c1800a030221ac0051ea901d60028074830700140c140a3800a028a02bc00500ad034600280d082d300140b44431800a3ffa05ac0050169014e0028052813f001404f4073800a01ca1a6c0050699049e002812683d700140f5403b800a00ea217c0050ac5011e002804681e700140794055800a01520ddc00503750e06002838086430014190442b800a1b4a11ac005046902660028098884700143ad4083800a020a210c0051ce5038e00280e2833300140cc441b800a39c220cc0051ff9105e0028c0c882b) (ReplayFast.packedGroup 6 0x360008365058602fc174800d15c600041b282c32026003405f827905d200042458f01009a002a006c3650586000405f901304f20ba4032921d0cd20c041b282c300020e34032921d017e00340148ca9024a01d40008365071a328401d844501020f9422f40818ece1e02014c36505d2404c3358157011200a485c84c309e602c40b9406586ca0b0c0008349001a056496581712026097c0ad80bf0b461bb4032815700ea3e041cf82c507560b4c8f34065871a048408885f10bee4e0a006c00106ca4b2c0b8815b0db6167491d85a31f02117a000c14500ca0d94965815b02e2404c12f8001024e1a1c90e85a300560642000c065202609cc1b292cb02da0ba40a2865500021a0c049859f056a02141a5808f00520974006815e80cb051432a808100ca1a0c049859f027605c41a9835121a600a4059810e82770204032823d0de20d942cf80931f56069409d83650b3e024c0d28fab0d0606a40248f8b0e1a14fa087d4cb217101960158081071201941b78001028a03e4060c17108d610e2032c5b913f202041c4836f028a1954000802b01f205c423580650182128c24940f980ea03e408741758992460207cc47d01f20f6416283e50f9903e623e922f0d360e52040d211028a020412f8273031e0a6c14a8299001a03e42d1802b02ea056c0b881919f024d041eb417586ca02040c7829b053209cc14a800d000201d40a285e502ea4a6423e843482eb11ac18640f982ea1bf2006c1450caa08e411e80af1f5600340b680b301f208ba0c7c081028a19540c78ab90322167c049868304e60d947d5891706aa00a46904191816227520c7c08104be0514011800100ea0d940ba86fd0dee118436c80870562082471c8d8f08fa0f420bac00100ea05142f2808104be1a1c32d4127800201d452181448103000403a81450bca0d941ad835702b605c409390d301021b6422440818df21bdc2d18687213e0202093c36506b605c40008075028a179409386d90d061bdc343909f0869049e1b283570d760cac000832f1d4602ac05782410e82049a0a2c00108e60112087c14508ad02060158f8107ad00d623e86591e8a1aac12f82f504123a8a000c681006a079c235800123f900d6340880b006a0004040810f2026487412f8175030744fc07141758d0e4a44022410f865e043a0a2c3c505aa09da091c4f90245043e04083650d02021c08782b082470ff420f8f10821f0d943408081006a000440582cf092a0b0c02282c70166048c1b7810e8247115c1ca847d19aa0f62087c6810dfa44fc34b4081843e08741b280350d020b0c011880b008a0b3c24a80810bde043c174829c821f082419781831c720f441d4836109d611f416a8f1101663bb2040c21d0412008c0718243010218f40c1408185d2067a000c3650d0200041ea85a30586202c02282cf0102043c071812307820f5c8c082630991048e23e8efb0f9a02ea087c80b008a048c067c47d21a902061b286810586202c398840f07f61bc418e8bb880030b3c00082d900d10006043812310160b3c24a8023008a020400040ad8d124c5c071400188fa0002040d2bd06ca0cbc04082e9259639940b680ce81030cbc8b3833680034af43408c9b0166436412180811dda02b454c8001041233cc1288182806b008c40582cf06ca05c423589fd006a1bc41ac86bb05ba1ae425e808725e2069408780d704120be201ac46b02e20d9406081ff00ca1adc1e7803482470b3c1ba8276806b1a0401a935d105e1852060c17108d61302035c12300d6101c04d9383132600ec0a280c109e2095495241459cee01d42e18434824701ac20389930182166474940c180ea104c73b835f0c0a4902035c993270603043e580c1080e264c9c180750c8e0e8c219920f023a4ec40ba85fb0b46240c1f884db00d63e042e5846f02b606f495c842e8183101c73b8993270601d401d8123028a026c19b836b1cb610045c4881b2596404c0fe815b02da05c404780c0828b101c4c980751cb610040c99251070e051457d412380ea101c091803b1cee0bfc209414582b605b40b882030181048e01d854b0565040e9c1868106ce00fc44487b90e124d8c2dc800f0e120d1c57990df0df213dc0bc9103264a040c6ce8dd10aca0c6c6e540e986ce4222053cfb300da063a050c889022901ee23282f680db0c5403d832c801f45848bf870707d60814188800f0b9e0794963405f8c8e01d2007c00f22fe081438383ab0e12079468e83d700ce458401781b708460644203400fa2fe4584383802d07d61c240f2800f046e07ac268842300be4b0c126405f840a1c1c8bf916107d60284053806d00bd029e8b082050e0e45fc1f580d700da43a2050c1e509ee175a02fc2050e0e13448bf916107d6017c0f284f707da048c06b85bd0a76046c9d68da719162a346a283df0f06446202fc70903ca34748b080d700bd003e8bf9161040a1c1c38483eb03ca347426880d7001e017e05080a7219e43a42eb853b0461003e8b0820509a21c1c8bf83eb0846137c075870903ca3474271832503d603a41d7823501ae017c00790e881d305e41a3400f81ae369c28e8d232016118c23384111a8a2a340b08d351a723ba41bd800e80bf45848bf82050e0e0fac268870903ca347401684df09c60c940f580eb075e0f8c1e58423046a03a409180d7028a)))) (q (q (ReplayFast.packedGroup 6 0x11d406e80e30c6a01d40319141015d052e1d585230a4201d40319140828f013409d83ae811310e40ad81711d220eba026c04d011104ee4cf818c81b70ed4126815d0b4612da027c0610dd21b94208804f049a0f2c1da811502ba09a403285a305a615ac5e18f49179e056c1d7804504be0d6c65a835c809f1044027813b00e9013e16f8061009e036ca2583ba81b7013c1f284111c720854043804508fa45e434c922e809f0b7c20880610dd21b9401782c5009e0f5c22c8e3905ee021c2118209042e036c02292450bca11f483b86a704be0f6c38782ae827738e410486e50182011409d83d708fa43540c1413b85be13f48628182823f07cc0d840878276030403a8061010e0eec1eb83cd258205bc196408780c2021c1db9243073d021e08f86db0dca03745c08b8908ea168c254808709c20b8a09dc3c500c20a2c06080750dca04ec1bf82150c6a050c8e580e282770f14030828b018201d4015924305890306030810f01820a2c1e283b507b246fc093837f002e394c1ee4127a37e082495f8f0f02850306087806101820f2c263811503e209a2060c10f0be2018437486db1d4a073c09d80c10512049c046413b87660d84093d23b25960c1496440c1839203041fb839a8183043c2f8806100561314060809da85e234c04e848f26b90306030810f005613142f886e90db603041f8846102aa1bd425c82dd0cd64324123410f8b2a10440878127029604ec0a3806482971b942f8806104960a2c1f483c507ba052c5f1898f06fd052e0a78b89124a0ea407184af021504ee093810f0b2a104409d814780c2025c00b8145851203ac17140178be2005c40388d2812f17c417b82fb05ba082400b8271012e0b8a09dc127021e01842ca86e50be2092c36d813b0df20dbc79480610db60edc1cf831523de48ec165413b80c22f8c20885950be21ba437285a303a215a423a80ef04be04ec1e683b7073e10346ed924082771b949334127882216540308115076a0574032826900e6168c169828f1e1e15a2087c595082201847528115049a0ed40ae806524d9030636d8e85096a1be43c981548163409c1de408789c215b40b0802e80c316642ce86db010e018416280bb00ce305c81340618db6166423580c1021e021c05886e5001a138477d8475008a037407180811f02056c1d385cb037a03447ba806101ae333c255410f898e0ed41f38764810f03042cc846b0b3a02c42cf810f09c2127409280870ece00ea043c59f0b3211ac2ce80b10182043c2708475093e3bec0228127093a2df406b8f8102b60754043819c824f026c1fb829116d203ba092c489098d043e27580ba81831b94006859f07960cb4810820904ee327c26b80748173106c81040b18b461b94006859f0dd21b6c37c836f01620f2c19683c51e521c9c1e640b18db6168c37c836f016202e42cc859d08d60304087812182a605d2087c6e5001a167437482e307561c9c16240c1807202bc22f40b98b321b9400686e907b20ecc2638f290e4e0e72058c6e5001a1b6c2cc80b100ea018c3a940b18db61be41b786e5001a1ba4301808301360e541f387270c8e09ea057c153230102ae1e6827707963a741964093a2da0f62044c0890002024c05580be812700041b28093010a0a7c04d80ab890a4e0a049c2b90111023e8dd80e2810b000433d88bc80d301a449a838900d21c240ef836512b901a6000825b00be000405f804d8cf20032014c1f100e900360608029001900e626480530f1100a602693830002223a006c085001a1c0c1058068801b00041b282c3017e02ac12f803908ea00a4032804d01c60034057835901621bbc334820b0126023c05c9267039e09a2058c0b101c502be1b28001001a00a4161804d00ca02ac12f80bf04f239f40ad856b0b461bf40498669015d02e631e810a815f08841078d20811f0b2c0478360815700e423a8001009a038c1b282c3017e03bc0c2408580020b6c1b2800d00021c0c1c492e923fa21c405781590476065c055853702a21dd201cc085000200a4032804d06ca0b0c00680bf0caa15a42d191fd0ade056c0a3835b06ba092416e86b9007219c4377820b157e02e413484c7076a0f2c0f881248173038c0c283c325a50216000802900ca0d9416180bf0ad2168c8fe80850bfa02247dd86108113000404d4085805200040328365058615a42d1856f02b602148fe80bf01120d3c98686f9092e1b6c39c882f03aa09c411140b190be0612044c365058600a400080650ade056c1ac85690b4602148fe80bf04f2097c026800d01121b6c37a86690126083c12b409381c601d409291bb059606ec79683a88113056437785d8810b01340008365058602fc67d866d0dfa1bd41a786db02aa0bbc55f81950112068c0d281d50a4d019627e845e809b00041b282c3017e121404d800106ca0b0c05f800d287a34aa014c00d00020d9416180bf00ca00a49ec80dd0d2a0134a1a83c922363b6455f404d80ea3e5c001402986ca0b0c00080bf001a038c014804d0596073c0c2404d86ca0b0c00080bf1ece0034026807501022b1c042808f875207c41e8408586ca0b0c014804d00ea000405f80e31c72082499781488103038c31e83a2809b000405f8603009901961b2859d02e2052c25e81472496123c5dc404d800202e4005402981c6167409294410291) (q (ReplayFast.packedGroup 6 0x5a2021d2810032034c246822680630ba4141832700d2494473d8387032609cc02180490542079c8fe92e90e7e12b418293890c4a00c2024c327050601a486e40478bde00fa021c3870326457a020c15b097100fe8ec829c80574adc071401f803e013405f83130019007e013801f005600fc3cc800300a6026c03184cd013648e41ea8153008e47349d2403f83f2007a019c597009d007e019801f004d00f61eb80eb077500ce013800303d61034961802c8057000c013840d08ba000c013840d073e0adc3cc809b073a2a0403184c8804f002c0bb84850941002e1268269076a05742dc8187098d000e81780030016264a010c4cb0739002610a80328007000c0158116800700240018e070dca002c3088ac320bd000e8178003066640bc01d800b0012429471683fd09f237340108cf5026a3c52010c0a9001640bc01d8009214a38b41fe84f91b9a398c0998f14801300ac010800905561834305888f1e010026094803d05ba40bc01f80270012008406b800b00063b3c27c83fd008203f415588bb07f60bdc81784c7049a0ed498681c9075e3ecc230403d8012002c01e4041866a07a42158e62807f3b3c004902f0a0e002c01082ab07f64a8401380d707fa00ac096817707aa03cc02b83cb21ae09a201ec94d1e01009e817800b1d9e000c4b183fd09f23ea40048021007614cc199805c8013008400180091f9e141c95982ab07f63842004c0c3004e103c3ef8f011d9e46fc8178027081209140018fcf00160ff409e9191120a035c979803d0b4614ec02a80090b8d00f60108507097a40bc00584090245009e15580218016000c28386e50b3a14a40108ad903a617d42f78d8b03d90086010859d1afa030c294859b08a61654005902f1a5a13e411893891bae14ec09140218a521b94005894d0c1d002e00580030a0e00847ae80f501fa10cc8318274804340bc071800b01ae01040018487003f0bec854801b8596005610680d48017381c22986e90a0e388c71480410b4a40bc001800b270606d42f58b0122420c6418780cd096217dc1998199008a08cc750847d0155002e8178e292706388c20280030a0e10cc83e9063023609d2004c0091e1a116c67840098886112c67a40038006002c00485070da21b6436d888f0556354c33b400b802a04dc00540158006141c00a801b07f6100c01f85ef04223fea00dd2db22960054001850700361b94a2086130a6205f42f782d68037141c0048003002a0cc430a85ef1c464b6c8a58015000604040318af0802b000c283840f037e000c207801b116a005200dc01b0016002405340158006103c00a8049274a002406b80f30261002e00180090016006c00e840f1a4a45d401d801f007a012402180ff03d210ac013802109b6093c19b841900b632f2013c003001634940314021885607a42078271004e007430185190042126c33f8229163210dc07180b323b61a5c025807700da0fbc220879d1976323465b872d1ff101b672a8e6d1aaa1de41a6404b9cea06041a6402189f239ac66284550125007e00580158006103c711400b8006141c00f800b002a4e7c194851322b50056001800b1c5a429400f801503d210ac010803b09f20ff46d88cc50852027c09a89068043007c00a806e8017000c283800b018e354c005801f0675002e00f800302022b1c0018009001642547dd81c08017007c08080091076000c06b800b140a452a005c009003e00ec00a800b00420ed426381cb0272241a010cf75062a0ecc53983dc803f007c00a8003023a253471183291e01007e7d48507002a000c08e894d022200240b580d71e020b7417b8451018204c200ac4470007000c36d86d10012026c010801f0036141c00180090b36167404a81db03ee01d42298e7b02f6005402540218012141c12980030b3600242ce807508a61654036815b009603dc0709389000616740109175087a1d8a070c03b0856062c0c480e100e503de0bc80a79cf6064c13e406d8006166c004859d00da433c9e48e2280971674004804a80db000c004859d00ea01b4025c24d00960eda036c009002b066400a404b842a012a00ac0030b3600242ce807508a61654374801504d2012e17d8f630ed9005600a804b05d20d64928835d06de097c0a1844c80970ebc1d9806d065a357c025803b064a09ec70a83dc8097071c07080a6802b058469d902100e5000e81780030029002e1e58f750659000e00192db0006381c07b800901fe01d41ea800b07e6070402285e508d1002e0058003078e44ea005ce07000603dc28385a503720844005400380ea000c03a8e070556012c7ec80e30bc60f54004846881271734049839c80a3014413440bd8c0602f2065c269067200cc06585db0769032e1348339006616e419c80330e0206ac78f804517021052045c269067200cc380808b0b461be41b781090431022e134833900663b3c13483390066022c071867f0e023d041a3806502a211d406e841704fe0554065836c82ab17bc33f834706724dcc007824d049605e40b08d98811709a419c803301160d1c032815108ea12ec0a441518ad20d1a045c26906723b3c0194089898e0eac1c8849b08c204940ae808b00c202240a583ac829f018c03a414b87e221720a3c3ab22821242057c147075a0eac1c8806106d619f416184c709fa052c06b82cd1b1a) (ReplayFast.packedGroup 6 0xe6014801700320b8400380390082107412f804f0392070c1f082f7204207741ca8f2901da037c0b3820903de0b1c20687590eba3f94153822520a601c403c826d08fe36fa027c397008300e40ad800709d6305c36d84388073005c00c8007152600ec01484eb26063a4401c932d131a168c0a5808c80730dbc1c9846103c500a62308061000e13ac00b801905c200a417b80d70072056c26084751b7e01e40ce81a5037a1b742d54039802e001c00c902104124c0c6fb836f182e097c37e868710661a841cf82c70d9900a600b8019000e2a4c01d8061001e0ce41f8843910ba496c29e81fb02b648dc23a8df71d221d4c0278dbf04be0b2c36c86dd00f2394c15740198032102c03a8017000e16f41da800f00c604ec1d64019800e16f402083b5024a0f2c00c9179008a02bc134805b0051006600385bd076a02241e5400f800e16f400783cb00820eac0a380610242054c27d846104361f32007c993002e0ce400385bd07fa003c0228019007a408410482c500ba00e42a781130d0249141d2811d129a18549a482eb217e0a9202ec2e105ee035c16289071c3206f4017806100ba0e7c1b58681084e069c393815b00f20e4c6fb93231b7d01768108283087d00f609084c902a6241c97a852513da1f34255851f035e168c076847508f216cc27d87c7097240340ad925300f900660528276801f005c8108209237e264a003c00f000e011400c8347007a01d42828434807b1c0400b855900ba0f2c7ba8003007901763808559002e011402e80e3022a1a04729913e80bb033c1a34019802e003c263902104120acc03a8681227e0202007c007002e0ce40078099002e011402e805f079a3dd400180d7068e11f40328321081a3cfc0ec815b033a01e400c405f80ba0d1c3808045002e09946fb8f9106de42c47a2865d077e0f142408373068a45b41098fee80bb0ed41a38045079611f400b8339082e09a4380865d21863ca2007c007008a005c00784c7073a3a741d1400f801e017c0c682d1068e011402f83cb08fa005c13283391e8a1a1c558827f092a3b741d08ed6801f003c00b8f7504d1016e05e83b4800f016c0038055856601d2003c05b098e015400b902104123dd406b80070182017425f830280bb016c00b84c71eea000c21d405b8e02001c08281150e02001c02a82830006044c04382f280ab001c00b805500ba1c0c003867d002e0ce402d8695278a0374183935680b7001c381802506ce005c16c83b106de0e2c07183610d920e8a02ac0a1098d001e02a800700b6017e00b805d801e3dd2003c4c7000e46849c14007801e45940398003000d015602a84c7076a02f403a810f175d016e1ce846d2042005a02bcf890215015604d8ea5002d013e0f893828083036c1e540198ad2129c2d1830a800f17c433c8be3000d005e00b801f0031008e31e802a8033005c196827b09aa0ebc18a827b041a0b4400c869508024cd412f828c803309ec02f83af062a09ec97186ab05a2083414980450bde006424f84eb0cb21c141d94019875e0c5413d820d05a200641ea83af062a09ec10682d1234a03cc011828901ae0f74030829322da183c03c81bd0dce069a011c2d1075e4b0c17293cd0d410066022828d2646129200bc0170032008c00b801904f6100413180a4806701e49f4402381a2038a00cc01900620a8c05b401980060004011804500320d1c0198041087600f423883e909d6118490e868707ea1a82020c3632592097c1c6802323a61a1c23086fc8067000401180190066010491b83f108c214f2026d0a901190106000834708f6008c02083e90842118471c820907e207ec25c83630dca1b6c3b286f9058e0d4c15440418002008c1b1803500820a2c1d482df07e2118417c81fb0972082436d86f90dca056c1a9923f1c250106854808d231a0fc42308040806b42a41d24019804600040228019006a11f401e8287006500d60008023098a0d8c01a807513fa0154019804f009901561b192dd2501013e34386ef0cb23d14354825f24f63cfa026c00108f601342d183630dfa0dbc0278d8d02b601547a284d304be038c160835c80ab02b41ea91790b7e4602027c0bb089e0b12026c4e108f60b1425b802e806b180c6c7825f01f20dbc1ab835b05e24e2200cc001004601140f980190d0201d42828033807a078200cc00103e60d8c02280d90032008c1b18c630d0e00d200cc03307a1005e00c80231712005c9c14019803219f4026804f227a133c081404f8cfa0064196804d00060b8c0f383b3098a0ebc33e804b00ea03c48df803b04121da4133404d80060cb41d7801905c613f402683b30e0204140a280970a4601d2026c2e3075e006419683dd0cfa048402580750be203048df809704f6087c10e81452256073c1b5908b0d2606f41728f3b04b1012e1f286350f9a039c0714019803211cc20040198cfa012c13d8019091e037426a401980960ebc2f8804d0032126412c81cf05c901369ae91be809717c404e404982b610e2021c04d000202fa00ec04306c600c4964827304be000408f838d2502484c174901f00920c8c08c938904ba012c00e8b6503ea0bbc25187df07a5010e1b1803125920a84139825f0002047c1c6928124260ba4021825d0092012c2fc860f16c9012e022935d00ea290c343806b0dfa177449f40498006))) (q (ReplayFast.packedGroup 6 0xa240bc801b011a0dc41c783b70d061c9a00dc20901ae001c8f4800510aa01d2009c0010a42004c02682fb0002003c0128005029d004e00080150a42003c012801b002600444c8945104f5006e000800f002a42a400d847b1322035200dc01f001e018c1428054802b00041da828b058a0054355944a802b005400083b505160b1400d86ad2895006e00f811300020ed4004800f05160b140039035004a006c07191670e560ea200dd2050105005600083b507d23dd41ee4001800e003400082fd02fe00541ee801b059e100200dc2e3062a0b4c1d7849b1e5245b40198019835a0bec146829301da0af403f83850f1a1ca200ac5c5002a005c1678e76802f016c0458074802b40841008015002e1b741048019042a3ca403a836f237e44fc78440198402082401080a504b5005e100820900c20b0c00b801b0032008604d83ff0046096a00cc39d00421e242e380190d42168c3e9839480373dd406b8209042a45b403a81bd0342069c0ad8df724a6097c022802b01dd005e100801580ae0dfa006c0850019000600a8001003d0056003803d002e005416283a5062e0e7c798925707f2073c03a4015802e001c01e8015003608041bf401b802a00f402b8016802b005c01e803f003600dc02482cb04ca00547964037800e0b3c0218074803713f400b800700c2011433d80370036097c6fb815b0082012c16581bb0be2499a025c201000d010643f8f2d01ae1e1c165401b800e4084104874f003500de00380450cf60dc471c899f1e6242a40ee8f29006e097c0cd93d9011d00fe00b803d000e00fc05183710ef638e479890a9072a0e5c0b390371d4d00fe01e80070082038c01f8075059e19fc2f78049059609949334049933e455412d403f802e00f40308043007e0b4c13291e68087005c3238007062e0352020c00700c21c4c01f82cf030900fe165838100921dea01ec01707ba0b9401e8315258609ea01ece4d000d005e01e83af007a00340428016807b0ed41d683710ef6056c798825f007a001c7d590d3037a0e6201ec3b5075a0dc47948268807708341de4039803e0c5201ac701019100ce106827a806340840a282fa805712cc1384025804a45042a78007005611ec009811d05d2007c15d894d007d00ae5bd84c9005e2644218402580ea191c218401388760162008c007029a11841f88e010871003e72c80068013001c00485db00121c04003800f0192007a007c00f07d6002401d80111cb60a241ee833f038a37ea008cf7505c5003e00487010076001c11e800f0022117c0038701047a003c72d831512fa0f72008c1df0021002601d8009004a010c0094025804a00ec00480e5150223f42a58309003e0ee4086803107b1009601d8009002703947ba80e50766152c5404009807602ec029839f00120fac0178053073e044c7ba82e30b6a056c96580348013001c1678075000e010c1718f752042035c104800902560e7a008c701047a4dcc09783690021003e14b88bc800f004c00783670e06005c0158007004a0b641d8836f20421074104825f01d1001e0158003007201d4323827700ce011400384eb002e003c1f2803d22f200ca01cc003002e00ac170800f06ce1c0c340804107ae396c01d8ee307a2012c02285f105b20244216827706de1a5401c404b8082003c1b38017000600ac1eb8e5b00763b8c34083390caa09dc176863d0412038c131831f1cc90106340800f223e001c00180170b7a00ac02086870eaa486c1b78461083a0b242624041800e13ac340800f002e0d9c19c86a1058e450c75282811ca60aa2015c003022a0eac1e58007001e0d9c38180170056168c23092f5265a048477d82d90c4644dc0de804507620c9433e836f075a06348d980398d92038a015c017022a003c38190df0df20eb41b782e706860d040ad825f0849004e00385bd001e004c09282690056486c34380510d4100ae00783cb00060eac00b800707c60e442d184611f024bd499684e102c605842a59137039a11dc12687690ebe0eb411682e704c20dec1a04013802e003c38180130056011401c826513be11845aa403980560114003801302fe005c00185bd001e0f341cf8291081a00f41c1803387e21184333402b802e000c00982e10056512c1cf402b802e001c00180531f1203ac43f821500ea049c13b4013802e02e400b8029000e005c001800f00260e7c72d803b0ed20b2c12d81410c8e1a1c03a921b039e168c26e84608027003c00b800300a6396c01d8769002e001c0018f8900a613ac8108209033202d4009803c80530edc7c483bc801f000c00740198b9a06f41c98ac4801f005c00385bd00320f1400782770c8e267c03a806307a1006601580170672001c00c9021041200a42758053073e044c019804522f211f41ea8dbf00f2352420340338056005c00c8ea5080d00ae0198017000e0064810820905c20bdc01484eb0056011475280751472012c36c86e50dce19f460b833d081900ce00b800700324084104802909d60b140198045005745e423e83d507ca4354015807480670b1400b80070032408475280750096085433e837e8053005c00c82e1000e00a4162803900c20bdc72d80d7007610e40ad930306de0fc423081fb0df211d436e80331b7d00e600c801707d23dd2014c01700320b840038029007200bc17b89910059) (q (ReplayFast.packedGroup 4 0xc4a25843e80170004003870326e604bc11e8075008a179400586470365002e000800726e600342004005803e0eba000c0150002004c00580070936004400283b705a63ca48b6803b204238e400c4005800e003c0028b8904de4e0a002c0130002001c08982b50772002c007867b00220a24018872706de001426484cb0b8e168c0a48ca901c500161048f25000a01d2009c00f0016004407592411eea0f5417d820904e201d422c8647007205bc13d4011800200bc00882d500cd00461ca8c9306de0cfc05d400b80020454005400f8002001c0078115002e009c1d7400f800e011400785e500ea19fc2f380e30d56041c17a400f800200440178013001e11c405d4013800200bc00a800705f63dd41718067087e264401a80ba8023011400984fb0d5a13f427f850105ee001c0a6800101d603b41f082f50022118419c801f03f60a0c23a865f0cb20afc0114013801200040228015000e004c07580ed01be006c00f8363004210848b382e9003a081c0168647008e01d2010c3e1000e38e4058836f06ee0de4010814d07e211840fd8c150df9008600f8283067200840ad856f1f02120c2d186fd0d0e196c011c1ef03ae09aa010c01f06c60ce41ad929904be120432d86870dfa168c7c080c502c9006e00080eb002a001c01890db0022) (ReplayFast.packedGroup 2 0x205e000c0008009000e001404580cb00e900060048001000e0ab42cf813e80130004007800d00220c541b3800b028a01ec77180088023007c00080fb0011003e141800d0016003c0a280f2801f0a0c00f400d80160ce40008007001a0d9c34182d90062082426c400d801600a400582e10672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40314 : (runProg 6 (evenMask 217) (s40314,get4 s40314 0) p40314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h58 h61 h64 h72 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z5134 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1751,Z5821,Z1751,Z1751⟩,⟨Z2556,(R (R Z7253 u28 28) u108 108),Z2556,Z2556⟩⟩,⟨⟨(R Z270 u8 8),Z4665,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5294,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1885,(R Z6638 u108 108),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z7482,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z487 u90 90),Z4857,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1358,(R Z5413 u90 90),Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z6858,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7735 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z653,Z4995,Z653,Z653⟩,⟨(R Z1577 u63 63),Z5598,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,(R Z6993 u28 28),Z2339,Z2339⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5170 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1771,Z5974,Z1771,Z1771⟩,⟨Z2632,(R Z7328 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z4747,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1109,(R Z5325 u90 90),Z1109,Z1109⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R Z7525 u28 28),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4896,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1392 u123 123),Z5454,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6890,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z701,Z5040,Z701,Z701⟩,⟨Z1637,Z5641,Z1637,Z1637⟩,⟨Z2396,Z7060,Z2396,Z2396⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5206 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1822,Z6126,Z1822,Z1822⟩,⟨(R u52 Z2675 52),Z7405,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4785 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),(R Z5350 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z6786,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z577,(R Z4938 u90 90),Z577,Z577⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5490,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6923,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3412⟩,⟨⟨Z762,(R (R Z5078 u84 84) u90 90),Z762,Z762⟩,⟨(R u65 Z1689 65),Z5691,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z7107,Z2461,Z2461⟩,Z3729⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4545,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1025,Z5254,Z1025,Z1025⟩,⟨Z1845,(R Z6434 u108 108),Z1845,Z1845⟩,⟨Z2748,(R Z7447 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z452,Z4819,Z452,Z452⟩,⟨(R u57 Z1242 57),(R Z5376 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z6817,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z7654,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z609,Z4964,Z609,Z609⟩,⟨(R u126 Z1530 126),Z5530,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,Z6952,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u72 Z801 72),(R Z5107 u84 84),(R u72 Z801 72),(R u72 Z801 72)⟩,⟨Z1725,Z5748,Z1725,Z1725⟩,⟨Z2507,Z7182,Z2507,Z2507⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4223,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5142 u84 84),Z864,Z864⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨Z2593,Z7294,Z2593,Z2593⟩⟩,⟨⟨(R u72 Z288 72),Z4685,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨Z1902,Z6713,Z1902,Z1902⟩,⟨(R u56 Z2826 56),Z7495,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z492 u90 90),Z4863,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5421,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),(R Z6865 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R Z7743 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5006,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1583 127),Z5610,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),(R (R Z6997 u28 28) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1789 u43 43),Z6006,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,Z7347,Z2658,Z2658⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4755 u84 84),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1124,(R Z5330 u90 90),Z1124,Z1124⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6750,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7553 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,(R Z4906 u84 84),Z550,Z550⟩,⟨Z1430,Z5465,Z1430,Z1430⟩,⟨Z2180,Z6894,Z2180,Z2180⟩,⟨Z3372,(R Z7833 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z5052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5656,Z1649,Z1649⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z7072 u28 28),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5215,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u52 Z1826 52),(R Z6194 u28 28),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2680 52),Z7415,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4792 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1183,(R Z5356 u90 90),Z1183,Z1183⟩,⟨(R u7 Z1984 7),Z6792,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z7608 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z584,(R Z4942 u90 90),Z584,Z584⟩,⟨Z1475,Z5497,Z1475,Z1475⟩,⟨Z2254,Z6927,Z2254,Z2254⟩,Z3422⟩,⟨⟨Z774,(R (R Z5083 u84 84) u90 90),Z774,Z774⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7122,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3753⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4571,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1041,Z5266,Z1041,Z1041⟩,⟨(R (R Z1865 u108 108) u116 116),Z6510,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2758,Z7455,Z2758,Z2758⟩⟩,⟨⟨Z458,Z4824,Z458,Z458⟩,⟨(R u121 Z1274 121),(R Z5390 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2042 56),Z6831,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3209 126),(R Z7688 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z623,Z4972,Z623,Z623⟩,⟨(R u126 Z1542 126),Z5546,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6961 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨(R Z807 u79 79),(R Z5115 u84 84),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R u57 Z2521 57),(R Z7192 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R Z5151 u84 84),Z879,Z879⟩,⟨Z1759,Z5845,Z1759,Z1759⟩,⟨(R Z2608 u116 116),Z7300,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z292,Z4703,Z292,Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5315 u90 90),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6718,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2838,Z7506,Z2838,Z2838⟩⟩,⟨⟨(R Z515 u43 43),Z4881,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1373,Z5441,Z1373,Z1373⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6873,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z7754 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z679,Z5015,Z679,Z679⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u126 Z2382 126),Z7022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4355,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z5185 u84 84),Z924,Z924⟩,⟨Z1794,Z6046,Z1794,Z1794⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7358 u28 28) u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4762 u84 84),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1128,(R Z5335 u90 90),Z1128,Z1128⟩,⟨Z1955,(R Z6769 u28 28),Z1955,Z1955⟩,⟨(R u121 Z2951 121),(R Z7578 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z557,(R Z4911 u84 84),Z557,Z557⟩,⟨(R Z1443 u90 90),Z5469,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R Z5063 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z5666,Z1656,Z1656⟩,⟨(R (R Z2426 u43 43) u63 63),Z7077,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4485,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5220,Z976,Z976⟩,⟨Z1831,(R Z6334 u108 108),Z1831,Z1831⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7428,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1195 56),(R Z5365 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1992 7),(R Z6796 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z7623 u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4947 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1485,Z5509,Z1485,Z1485⟩,⟨Z2258,(R Z6936 u28 28),Z2258,Z2258⟩,Z3428⟩,⟨⟨(R Z782 u8 8),(R Z5091 u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1704 65),Z5715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z7134 u28 28),Z2484,Z2484⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4627,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5272,Z1049,Z1049⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6534 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2767 u125 125),Z7469,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z462,Z4839,Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5397 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z6841 u28 28),Z2067,Z2067⟩,⟨(R u127 Z3247 127),(R (R Z7693 u28 28) u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z635,Z4981,Z635,Z635⟩,⟨Z1554,Z5570,Z1554,Z1554⟩,⟨Z2323,Z6975,Z2323,Z2323⟩,Z3500⟩,⟨⟨(R u1 Z819 1),(R Z5122 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1739,Z5774,Z1739,Z1739⟩,⟨(R u121 Z2538 121),(R Z7211 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z5165 u84 84),Z885,Z885⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,⟨Z2613,(R Z7310 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4736,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5320 u90 90),Z1105,Z1105⟩,⟨(R (R Z1923 u69 69) u103 103),Z6723,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7516,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z522,Z4887,Z522,Z522⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,⟨Z3326,Z7770,Z3326,Z3326⟩⟩,⟨⟨Z687,Z5034,Z687,Z687⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5632,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2390 126),Z7056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R Z5200 u90 90),Z940,Z940⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7384 u108 108),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4774,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5344 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z6780,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4916 u84 84),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1447,Z5483,Z1447,Z1447⟩,⟨(R u107 Z2230 107),Z6917,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3385⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5680,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7085 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4507,Z141,Z141⟩,⟨(R u52 Z983 52),Z5247,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1835 52),Z6378,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7439,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z441,Z4811,Z441,Z441⟩,⟨(R u72 Z1222 72),(R Z5369 u90 90),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u7 Z1997 7),Z6805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),(R Z7639 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4956,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1496 u125 125),Z5519,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2262,Z6940,Z2262,Z2262⟩,Z3445⟩,⟨⟨Z797,(R Z5097 u84 84),Z797,Z797⟩,⟨Z1717,Z5736,Z1717,Z1717⟩,⟨(R Z2503 u108 108),Z7152,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3868⟩⟩,⟨⟨⟨Z247,Z4643,Z247,Z247⟩,⟨Z1067,Z5288,Z1067,Z1067⟩,⟨Z1874,(R Z6550 u28 28),Z1874,Z1874⟩,⟨(R u126 Z2803 126),(R Z7475 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z477,Z4845,Z477,Z477⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5403 u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6847 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7706,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4986,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1559,Z5582,Z1559,Z1559⟩,⟨Z2330,Z6984,Z2330,Z2330⟩,Z3506⟩,⟨⟨(R u65 Z845 65),(R Z5130 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z7240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5136 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,Z5823,Z1752,Z1752⟩,⟨Z2560,Z7259,Z2560,Z2560⟩⟩,⟨⟨(R Z271 u8 8),Z4667,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z1888,Z6654,Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z7485 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z489 u90 90),Z4860,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1359,Z5418,Z1359,Z1359⟩,⟨(R u57 Z2100 57),(R Z6859 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7736 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z654,Z4997,Z654,Z654⟩,⟨(R Z1578 u63 63),Z5601,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2342 u125 125),(R Z6994 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5172 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1777,Z5986,Z1777,Z1777⟩,⟨Z2651,Z7337,Z2651,Z2651⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z4749,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1113,(R Z5327 u90 90),Z1113,Z1113⟩,⟨Z1937,Z6737,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7533,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,Z4899,Z546,Z546⟩,⟨(R Z1393 u123 123),Z5457,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6891 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7799 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z702,Z5042,Z702,Z702⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨Z2401,Z7062,Z2401,Z2401⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4429,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5210,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1823,(R Z6130 u28 28),Z1823,Z1823⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7406,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4786 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5352 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z6787,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z578,(R Z4939 u90 90),Z578,Z578⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5492,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6924,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3413⟩,⟨⟨Z768,(R (R Z5080 u84 84) u90 90),Z768,Z768⟩,⟨(R u65 Z1692 65),Z5693,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z7112,Z2463,Z2463⟩,Z3732⟩⟩,⟨⟨⟨Z165,Z4547,Z165,Z165⟩,⟨Z1030,Z5256,Z1030,Z1030⟩,⟨Z1848,Z6470,Z1848,Z1848⟩,⟨Z2749,(R Z7448 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z453,Z4820,Z453,Z453⟩,⟨(R u57 Z1244 57),(R Z5377 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2036 56),Z6818,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3206 126),Z7667,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z615,Z4966,Z615,Z615⟩,⟨(R u126 Z1535 126),Z5540,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2306,Z6953,Z2306,Z2306⟩,Z3471⟩,⟨⟨(R u72 Z802 72),(R Z5108 u84 84),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z7184 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4227,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z869,(R Z5146 u84 84),Z869,Z869⟩,⟨Z1756,Z5838,Z1756,Z1756⟩,⟨Z2596,(R Z7297 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u72 Z289 72),Z4687,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1088,Z5308,Z1088,Z1088⟩,⟨Z1903,Z6715,Z1903,Z1903⟩,⟨(R u56 Z2828 56),Z7500,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z493,Z4866,Z493,Z493⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7748 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5010,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1586 127),Z5611,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2347 u125 125),Z7003,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4329,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5178 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),Z6010,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7349 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4756 u84 84),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1125,(R Z5332 u90 90),Z1125,Z1125⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6754 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7554,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,(R Z4907 u84 84),Z551,Z551⟩,⟨Z1439,Z5466,Z1439,Z1439⟩,⟨(R Z2183 u108 108),Z6895,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R (R Z5057 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z5661,Z1653,Z1653⟩,⟨(R Z2423 u43 43),Z7073,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨Z1827,Z6238,Z1827,Z1827⟩,⟨(R u52 Z2681 52),Z7417,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4793 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1184,(R Z5357 u90 90),Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z6793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7612,Z3071,Z3071⟩⟩,⟨⟨Z586,(R Z4944 u90 90),Z586,Z586⟩,⟨Z1476,Z5499,Z1476,Z1476⟩,⟨Z2255,(R Z6928 u108 108),Z2255,Z2255⟩,Z3424⟩,⟨⟨Z777,(R (R Z5084 u84 84) u90 90),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5710,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7131 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨Z182,Z4575,Z182,Z182⟩,⟨Z1044,Z5269,Z1044,Z1044⟩,⟨(R Z1866 u108 108),Z6514,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2761,Z7463,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5391 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2044 56),Z6833,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7689 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z625,Z4973,Z625,Z625⟩,⟨(R u126 Z1546 126),Z5549,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6965,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨Z811,(R Z5117 u84 84),Z811,Z811⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨(R u57 Z2524 57),Z7196,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4255 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,(R Z5152 u84 84),Z881,Z881⟩,⟨Z1760,Z5848,Z1760,Z1760⟩,⟨(R Z2610 u116 116),Z7301,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z293,Z4715,Z293,Z293⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5316 u90 90),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6719,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2851 u63 63),(R Z7508 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z517 u43 43),Z4883,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1375,Z5443,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6874 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R (R Z7755 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z682,Z5016,Z682,Z682⟩,⟨Z1614,Z5627,Z1614,Z1614⟩,⟨(R u126 Z2384 126),(R Z7023 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4361,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5188 u84 84),Z926,Z926⟩,⟨(R u107 Z1799 107),Z6058,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2665 u123 123),Z7364,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4763 u84 84),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u7 Z1132 7),(R Z5338 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6773,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z7582,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z559,(R Z4913 u84 84),Z559,Z559⟩,⟨(R (R Z1444 u84 84) u90 90),Z5471,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2188 u108 108),Z6900,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3380⟩,⟨⟨(R u7 Z719 7),(R Z5066 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z5667,Z1657,Z1657⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7078 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4487,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z977 52),Z5233,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1832 52),Z6358,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2686 52),(R Z7434 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1197 56),(R Z5366 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1993 7),Z6800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7633 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4950 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1487,Z5511,Z1487,Z1487⟩,⟨Z2259,Z6937,Z2259,Z2259⟩,Z3430⟩,⟨⟨(R Z783 u8 8),(R Z5092 u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨Z2488,Z7139,Z2488,Z2488⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4631,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5273,Z1054,Z1054⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6538 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R Z7470 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z467,Z4841,Z467,Z467⟩,⟨(R Z1282 u90 90),(R Z5398 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u72 Z2069 72),(R Z6842 u28 28),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 Z3257 127),(R Z7696 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z644,Z4983,Z644,Z644⟩,⟨Z1555,Z5572,Z1555,Z1555⟩,⟨Z2325,Z6976,Z2325,Z2325⟩,Z3501⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,Z5775,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z7217 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4299 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z5166 u84 84),Z887,Z887⟩,⟨Z1764,Z5864,Z1764,Z1764⟩,⟨(R u52 Z2619 52),Z7314,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4737,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R Z5321 u90 90),Z1106,Z1106⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7518 u108 108),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u107 Z523 107),Z4889,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1389 u123 123),Z5449,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2140,Z6887,Z2140,Z2140⟩,⟨Z3327,Z7776,Z3327,Z3327⟩⟩,⟨⟨Z691,Z5036,Z691,Z691⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5634,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2391 126),Z7057,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R Z5201 u90 90),Z942,Z942⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7400,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4777,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5345 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z6782,Z1971,Z1971⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z573,(R Z4919 u84 84),Z573,Z573⟩,⟨Z1459,Z5486,Z1459,Z1459⟩,⟨(R u107 Z2233 107),Z6918,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3386⟩,⟨⟨(R u7 Z725 7),(R (R Z5074 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5685,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7089,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3692⟩⟩,⟨⟨⟨Z161,Z4531,Z161,Z161⟩,⟨(R u52 Z986 52),Z5248,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1836,Z6382,Z1836,Z1836⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7443,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,Z4813,Z446,Z446⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5371 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7645 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨(R Z1497 u125 125),Z5522,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2264 u43 43),Z6941,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3446⟩,⟨⟨(R u72 Z798 72),(R Z5100 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1718,Z5738,Z1718,Z1718⟩,⟨Z2504,Z7158,Z2504,Z2504⟩,Z3997⟩⟩,⟨⟨⟨Z267,Z4651,Z267,Z267⟩,⟨(R (R Z1070 u69 69) u87 87),Z5290,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1877,(R (R Z6554 u28 28) u108 108),Z1877,Z1877⟩,⟨(R u126 Z2806 126),Z7476,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z479,Z4847,Z479,Z479⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5404 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7712,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z650 u69 69),Z4989,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1564,Z5588,Z1564,Z1564⟩,⟨Z2332,Z6985,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u65 Z847 65),(R Z5131 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z7242,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4213,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5138 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,Z5826,Z1753,Z1753⟩,⟨(R u52 Z2576 52),Z7278,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u72 Z285 72),Z4675,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z1893,(R Z6674 u108 108),Z1893,Z1893⟩,⟨(R Z2821 u120 120),Z7490,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z490 u90 90),Z4861,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5419,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2102 57),Z6863,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),(R Z7740 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨(R Z1579 u63 63),Z5606,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),(R Z6995 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4323,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z913 u84 84),(R Z5173 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1787 u43 43),(R Z5990 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,(R Z7339 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4751 u84 84),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1119,(R Z5328 u90 90),Z1119,Z1119⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6738 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z7549,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,(R Z4904 u84 84),Z547,Z547⟩,⟨Z1426,Z5459,Z1426,Z1426⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6892,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7808 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z703,Z5045,Z703,Z703⟩,⟨Z1640,Z5648,Z1640,Z1640⟩,⟨Z2403,Z7063,Z2403,Z2403⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4431,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5211,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u52 Z1824 52),Z6138,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7407 u108 108),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4787 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5353 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z6788,Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z7599,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z580,(R Z4940 u90 90),Z580,Z580⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5494,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6925,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3415⟩,⟨⟨Z770,(R (R Z5081 u84 84) u90 90),Z770,Z770⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z7118 u28 28),Z2472,Z2472⟩,Z3750⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4561,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1032,Z5258,Z1032,Z1032⟩,⟨Z1851,(R Z6494 u28 28),Z1851,Z1851⟩,⟨Z2755,(R (R Z7449 u28 28) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z456,Z4821,Z456,Z456⟩,⟨(R u57 Z1245 57),(R Z5378 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2038 56),Z6823,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3207 126),Z7673,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨(R u126 Z1536 126),Z5544,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,(R Z6955 u108 108),Z2310,Z2310⟩,Z3472⟩,⟨⟨Z803,(R Z5109 u84 84),Z803,Z803⟩,⟨Z1729,Z5762,Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4231,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R Z5149 u84 84),Z875,Z875⟩,⟨Z1757,Z5839,Z1757,Z1757⟩,⟨Z2605,Z7298,Z2605,Z2605⟩⟩,⟨⟨Z290,Z4695,Z290,Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5313 u90 90),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1905,Z6716,Z1905,Z1905⟩,⟨(R u56 Z2829 56),Z7504,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z499,Z4876,Z499,Z499⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R u121 Z2119 121),(R Z6870 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7749 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5013,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1592 127),Z5612,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),Z7010,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4331,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5179 u84 84),Z917,Z917⟩,⟨(R Z1791 u43 43),Z6026,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7356 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4758 u84 84),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1126,(R Z5333 u90 90),Z1126,Z1126⟩,⟨Z1951,Z6758,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z553,(R Z4908 u84 84),Z553,Z553⟩,⟨(R (R Z1441 u84 84) u90 90),Z5467,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2185 u108 108),Z6896,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R Z5061 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,Z5664,Z1654,Z1654⟩,⟨(R (R Z2424 u43 43) u63 63),Z7074,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5217,Z973,Z973⟩,⟨(R u52 Z1828 52),Z6294,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7419 u108 108),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4794 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1191 56),(R Z5361 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1987 7),Z6794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z3079 52),Z7618,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z589,(R Z4945 u90 90),Z589,Z589⟩,⟨Z1481,Z5501,Z1481,Z1481⟩,⟨Z2256,Z6932,Z2256,Z2256⟩,Z3425⟩,⟨⟨(R Z779 u8 8),(R (R Z5086 u84 84) u90 90),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u65 Z1701 65),Z5711,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7132 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4581,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨(R Z1867 u116 116),(R Z6518 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,Z7467,Z2764,Z2764⟩⟩,⟨⟨Z460,Z4832,Z460,Z460⟩,⟨(R u121 Z1277 121),(R Z5392 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2047 56),(R Z6835 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3245 127),(R Z7691 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z631,Z4974,Z631,Z631⟩,⟨(R Z1547 u90 90),Z5564,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6967 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3495⟩,⟨⟨(R u1 Z814 1),(R Z5120 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5770,Z1736,Z1736⟩,⟨(R u57 Z2525 57),Z7201,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5153 u84 84),Z882,Z882⟩,⟨Z1761,Z5853,Z1761,Z1761⟩,⟨Z2611,Z7302,Z2611,Z2611⟩⟩,⟨⟨(R Z298 u69 69),(R Z4733 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1103,(R Z5317 u90 90),Z1103,Z1103⟩,⟨(R (R Z1921 u69 69) u103 103),Z6720,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u127 Z2862 127),(R Z7512 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z518 u43 43),Z4884,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1379,Z5444,Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z6884,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R (R Z7759 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5628,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2386 126),Z7042,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4363,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5196 u90 90),Z935,Z935⟩,⟨(R u107 Z1805 107),(R Z6062 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7377,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4764 u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u7 Z1135 7),(R Z5340 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,(R Z6775 u108 108),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z561,(R Z4914 u84 84),Z561,Z561⟩,⟨(R Z1445 u84 84),Z5481,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2226 107),Z6901,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3382⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,Z5668,Z1658,Z1658⟩,⟨(R u107 Z2428 107),Z7083,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z980 52),Z5241,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1833,(R Z6362 u28 28),Z1833,Z1833⟩,⟨Z2719,Z7436,Z2719,Z2719⟩⟩,⟨⟨Z436,Z4806,Z436,Z436⟩,⟨(R u56 Z1200 56),(R Z5367 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1995 7),(R Z6802 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7636,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z596 u108 108),Z4952,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨Z2260,Z6938,Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u72 Z795 72),(R Z5095 u84 84),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R Z2501 u108 108),Z7146,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4635,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z5275,Z1056,Z1056⟩,⟨Z1871,(R Z6542 u28 28),Z1871,Z1871⟩,⟨(R Z2770 u125 125),Z7473,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z470,Z4842,Z470,Z470⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5399 u90 90),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u72 Z2071 72),(R Z6843 u28 28),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7697,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4984,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1556,Z5575,Z1556,Z1556⟩,⟨Z2326,(R Z6978 u108 108),Z2326,Z2326⟩,Z3503⟩,⟨⟨(R u65 Z840 65),(R Z5127 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5777,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z7221,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4161 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4305 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5167 u84 84),Z897,Z897⟩,⟨Z1766,Z5954,Z1766,Z1766⟩,⟨(R u52 Z2620 52),(R Z7322 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4745,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1107,(R Z5322 u90 90),Z1107,Z1107⟩,⟨Z1925,Z6726,Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z7519,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u107 Z529 107),Z4890,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1390 u123 123),Z5450,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2151,Z6888,Z2151,Z2151⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨Z699,Z5037,Z699,Z699⟩,⟨Z1633,Z5636,Z1633,Z1633⟩,⟨(R u126 Z2393 126),(R Z7058 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨Z1820,Z6098,Z1820,Z1820⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7401 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4778,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R Z5346 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,(R Z6783 u28 28),Z1972,Z1972⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z574,Z4935,Z574,Z574⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6921,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3388⟩,⟨⟨Z758,(R (R Z5076 u84 84) u90 90),Z758,Z758⟩,⟨(R u1 Z1672 1),Z5687,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z7097 u28 28),Z2454,Z2454⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4535,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u52 Z989 52),Z5250,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1837 52),(R Z6386 u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7445 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z447,Z4814,Z447,Z447⟩,⟨Z1235,(R Z5374 u90 90),Z1235,Z1235⟩,⟨Z2031,(R Z6808 u28 28),Z2031,Z2031⟩,⟨(R u126 Z3203 126),(R Z7646 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z602,Z4960,Z602,Z602⟩,⟨(R Z1498 u125 125),Z5524,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2266 u43 43),(R Z6942 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3447⟩,⟨⟨(R u72 Z799 72),(R Z5103 u84 84),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R Z2505 u108 108),(R Z7159 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z4021⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4655,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5292,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1879,(R Z6586 u108 108),Z1879,Z1879⟩,⟨(R u126 Z2807 126),Z7478,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z481,Z4849,Z481,Z481⟩,⟨Z1341,(R Z5406 u90 90),Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z6856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7718,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4992,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1565,Z5591,Z1565,Z1565⟩,⟨Z2334,Z6986,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z5817,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R Z7244 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4215,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5141 u84 84),Z859,Z859⟩,⟨Z1754,Z5830,Z1754,Z1754⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7279 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u72 Z287 72),Z4679,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1079,Z5301,Z1079,Z1079⟩,⟨Z1894,Z6686,Z1894,Z1894⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z491 u90 90),Z4862,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5420,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6864,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7742 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨Z1580,Z5609,Z1580,Z1580⟩,⟨(R Z2345 u125 125),(R Z6996 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z4325,Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5174 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2655,Z7345,Z2655,Z2655⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4752 u84 84) u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1123,(R Z5329 u90 90),Z1123,Z1123⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6742,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7552,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,(R (R Z4905 u84 84) u90 90),Z548,Z548⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2171,Z6893,Z2171,Z2171⟩,⟨Z3359,(R Z7823 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z704,Z5049,Z704,Z704⟩,⟨Z1642,Z5653,Z1642,Z1642⟩,⟨Z2405,(R Z7064 u108 108),Z2405,Z2405⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4441,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5212,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1825,Z6142,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7413 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4791 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5355 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R Z6789 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7606,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z583,(R Z4941 u90 90),Z583,Z583⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5495,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2253,Z6926,Z2253,Z2253⟩,Z3417⟩,⟨⟨Z771,(R (R Z5082 u84 84) u90 90),Z771,Z771⟩,⟨(R u65 Z1695 65),Z5700,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7119,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3752⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4563,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1038,Z5261,Z1038,Z1038⟩,⟨Z1857,Z6506,Z1857,Z1857⟩,⟨Z2757,(R Z7452 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z457,Z4822,Z457,Z457⟩,⟨(R u57 Z1248 57),(R Z5380 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,(R Z6829 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3208 126),(R Z7674 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z621,Z4969,Z621,Z621⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,Z6960,Z2313,Z2313⟩,Z3475⟩,⟨⟨(R u72 Z804 72),(R Z5113 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1730,Z5766,Z1730,Z1730⟩,⟨(R u57 Z2518 57),Z7189,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4239,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,⟨(R Z2607 u116 116),Z7299,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z291,Z4701,Z291,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5314 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1914,Z6717,Z1914,Z1914⟩,⟨(R u56 Z2832 56),Z7505,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z514,Z4877,Z514,Z514⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6871,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5014,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5613,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u126 Z2380 126),Z7016,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5181 u84 84),Z922,Z922⟩,⟨(R u107 Z1793 107),Z6030,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7357 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4761 u84 84),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1127,(R Z5334 u90 90),Z1127,Z1127⟩,⟨Z1952,Z6764,Z1952,Z1952⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7572,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z555,(R Z4909 u84 84),Z555,Z555⟩,⟨(R (R Z1442 u84 84) u90 90),Z5468,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2186 u108 108),(R Z6897 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3376⟩,⟨⟨(R u7 Z714 7),(R Z5062 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,Z5665,Z1655,Z1655⟩,⟨(R Z2425 u63 63),Z7076,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3663⟩⟩,⟨⟨⟨Z87,Z4463,Z87,Z87⟩,⟨(R u52 Z974 52),Z5218,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1829,(R Z6310 u28 28),Z1829,Z1829⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7420,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4797 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,(R Z5363 u90 90),Z1193,Z1193⟩,⟨(R u7 Z1990 7),Z6795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7619 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z593,(R Z4946 u90 90),Z593,Z593⟩,⟨Z1484,Z5504,Z1484,Z1484⟩,⟨Z2257,Z6933,Z2257,Z2257⟩,Z3427⟩,⟨⟨(R Z780 u8 8),(R Z5090 u84 84),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u65 Z1703 65),Z5712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R (R Z7133 u28 28) u108 108),Z2482,Z2482⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4583,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨(R (R Z1868 u108 108) u116 116),Z6530,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2766 u125 125),Z7468,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z461,Z4836,Z461,Z461⟩,⟨(R u121 Z1279 121),(R Z5395 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2052 u8 8),Z6838,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z3246 127),(R Z7692 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z632,Z4977,Z632,Z632⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6972 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1737,Z5772,Z1737,Z1737⟩,⟨(R u121 Z2535 121),Z7209,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4291 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5155 u84 84),Z884,Z884⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R Z2612 u116 116),(R Z7303 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4735 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1104,(R Z5319 u90 90),Z1104,Z1104⟩,⟨(R Z1922 u69 69),(R Z6721 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z7515,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z519 u43 43),Z4885,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,Z5446,Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z6885,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7760 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z685,Z5029,Z685,Z685⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5630,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2388 126),(R Z7043 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4379,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,(R Z5198 u90 90),Z938,Z938⟩,⟨(R (R Z1814 u67 67) u103 103),Z6074,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2668 52),Z7383,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z387,(R Z4766 u84 84),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5342 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1962,Z6779,Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R Z4915 u84 84),Z564,Z564⟩,⟨(R (R Z1446 u84 84) u90 90),Z5482,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2228 107),Z6911,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3384⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R u127 Z2430 127),Z7084,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5245,Z982,Z982⟩,⟨(R u52 Z1834 52),Z6374,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2735,Z7438,Z2735,Z2735⟩⟩,⟨⟨Z440,Z4807,Z440,Z440⟩,⟨(R Z1203 u8 8),(R Z5368 u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u7 Z1996 7),Z6803,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z7637,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4954,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1495 u125 125),Z5516,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2261,Z6939,Z2261,Z2261⟩,Z3443⟩,⟨⟨Z796,(R Z5096 u84 84),Z796,Z796⟩,⟨Z1713,Z5734,Z1713,Z1713⟩,⟨(R Z2502 u108 108),Z7147,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4641,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5285,Z1058,Z1058⟩,⟨Z1873,(R Z6546 u28 28),Z1873,Z1873⟩,⟨(R Z2771 u125 125),Z7474,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z473,Z4843,Z473,Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5401 u90 90),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u72 Z2074 72),(R (R Z6844 u28 28) u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7699,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4985,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1558,Z5579,Z1558,Z1558⟩,⟨Z2328,(R Z6982 u28 28),Z2328,Z2328⟩,Z3505⟩,⟨⟨(R u65 Z843 65),(R Z5128 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z7232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4307 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z5168 u84 84),Z909,Z909⟩,⟨Z1768,Z5958,Z1768,Z1768⟩,⟨(R u52 Z2623 52),Z7326,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4746,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1108,(R Z5323 u90 90),Z1108,Z1108⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7521,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u107 Z535 107),Z4892,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1391 u123 123),Z5452,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6889,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7783 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z700,Z5038,Z700,Z700⟩,⟨Z1635,Z5638,Z1635,Z1635⟩,⟨(R u126 Z2394 126),Z7059,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4421,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨(R u52 Z1821 52),Z6114,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2674 52),Z7403,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z5347 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z6785,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7593 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z575,(R Z4937 u90 90),Z575,Z575⟩,⟨Z1464,Z5489,Z1464,Z1464⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6922 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3390⟩,⟨⟨Z761,(R (R Z5077 u84 84) u90 90),Z761,Z761⟩,⟨(R u1 Z1677 1),Z5689,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2459,Z7101,Z2459,Z2459⟩,Z3727⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4539,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨(R u52 Z1838 52),(R Z6410 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7446 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z450,Z4816,Z450,Z450⟩,⟨(R u57 Z1239 57),(R Z5375 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z6812,Z2032,Z2032⟩,⟨(R u126 Z3204 126),(R Z7651 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨(R Z1499 u125 125),Z5525,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2267 u43 43),(R Z6949 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3469⟩,⟨⟨Z800,(R Z5105 u84 84),Z800,Z800⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨(R Z2506 u108 108),(R Z7163 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z4031⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4659,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5293,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1883,Z6634,Z1883,Z1883⟩,⟨(R u126 Z2815 126),(R Z7479 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,Z4853,Z484,Z484⟩,⟨Z1352,(R Z5410 u90 90),Z1352,Z1352⟩,⟨(R u57 Z2091 57),Z6857,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7719 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z652,Z4994,Z652,Z652⟩,⟨Z1574,Z5596,Z1574,Z1574⟩,⟨Z2336,(R Z6988 u108 108),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5818,Z1750,Z1750⟩,⟨(R u121 Z2551 121),(R Z7252 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4191 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40314 ok40314)
