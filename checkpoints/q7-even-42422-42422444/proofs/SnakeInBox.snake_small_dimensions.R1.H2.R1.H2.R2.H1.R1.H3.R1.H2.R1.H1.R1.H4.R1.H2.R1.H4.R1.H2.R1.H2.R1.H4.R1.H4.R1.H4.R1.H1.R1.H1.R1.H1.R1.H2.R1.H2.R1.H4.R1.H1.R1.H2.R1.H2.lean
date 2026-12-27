import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28307 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 94566456066059) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 123152416636968) (lf 15235080355) (lf 15235080355)) (node (lf 15638012103) (lf 1035953267077333092) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 8560226081394077073430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 83569997578264) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 119858981978166) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130511268944838682) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 117108525670533) (lf 7527091322972686172188) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295834777) (lf 1130525564072607792) (lf 14295834777) (lf 14295834777)) (lf 3227927)) (node (node (lf 846764701413179532) (lf 819749693805658152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545760) (lf 9150611991234194735176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1035953273856082082) (lf 8560027917512914272268) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342687))) (node (node (node (lf 1597603) (lf 868363) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 105564659515436) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7231979448788838760480) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 125354526933016) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8486421108292781178934) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 1130514567882424352) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018103)) (node (node (lf 819742003801809042) (lf 136349911810076) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106115288719513) (lf 15301689444) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331868826) (lf 1130517868430622782) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260711)) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8486511192379956658252) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 8781541968785162420236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 112157300195339) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375714) (lf 864785694911365164) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448781) (lf 1103478675661520916) (lf 5436448781) (lf 5436448781)) (node (lf 7449944113) (lf 8560226089090658467876) (lf 7449944113) (lf 7449944113))) (node (node (lf 1319057) (lf 8412697165899917639704) (lf 1319057) (lf 1319057)) (node (lf 35737416605737) (lf 9150593966940080570422) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933445) (lf 1130525563267301412) (lf 5704933445) (lf 5704933445)) (lf 1720444884563640414)) (node (node (lf 12416458905) (lf 7822338307344378200092) (lf 12416458905) (lf 12416458905)) (node (lf 35738356211743) (lf 918839885556187200) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451407) (lf 1130534361910591562) (lf 69825364451407) (lf 69825364451407)) (lf 3473717)) (node (node (lf 87045020344130017658339344) (lf 954868679756480552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288199) (lf 8781415872393642328084) (lf 135805324288199) (lf 135805324288199)) (lf 3359103))) (node (node (node (lf 614411) (lf 7084252369413516525592) (lf 614411) (lf 614411)) (node (lf 95669055742090) (lf 981879283881033772) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 138001058545686) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 1044949475108126800) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 1008892084880736284) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 119860189937736) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 138001058709546) (lf 14161600663) (lf 14161600663)) (lf 3449251)) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 105561572851776) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 7231790286609372577804) (lf 15101321377) (lf 15101321377)) (lf 3260743)) (node (node (lf 7084274890716363292816) (lf 1117004865827602472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13893181639) (lf 1026940568922259546) (lf 13893181639) (lf 13893181639)) (node (lf 8121032807) (lf 6493974572352735019030) (lf 8121032807) (lf 8121032807)) (lf 85769020735499)))) (node (node (node (node (lf 286739) (lf 100062672109575) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1117019159881777254) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093896) (lf 7674566195271317061658) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 7084324427007554584600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 12214681654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1130525562596212762) (lf 6510223437) (lf 6510223437)) (lf 16712130791)) (node (node (lf 954848893111279748) (lf 8412535038512355262492) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015642841255) (lf 14228111444) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950489) (lf 138001461477438) (lf 16711950489) (lf 16711950489)) (lf 3490073)) (node (node (lf 4228128799) (lf 918828887084204072) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 8781415867995595816972) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 56628003282983) (lf 119858310889516) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 1130514566540247052) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960495) (lf 8560172043696106668064) (lf 7449960495) (lf 7449960495))) (node (node (lf 927837191354318986) (lf 10201579544) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819243183) (lf 8265096208204882935862) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130534359092019232) (lf 1728595) (lf 1728595)) (lf 2056411)) (node (node (lf 88520954929301) (lf 7822284264148849655836) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532897432) (lf 136354877866086) (lf 105565532897432) (lf 105565532897432)) (node (lf 794715) (lf 1130514570298343492) (lf 794715) (lf 794715)) (lf 3457321)) (node (node (lf 14966579351) (lf 12885426216) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 1026932872340865100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 6493929535256949604372) (lf 61029942616135) (lf 61029942616135)) (lf 3391859))) (node (node (node (lf 581639) (lf 1008926172627337306) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 7822338316140471222316) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1130514567077117972) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337840) (lf 828759099868315690) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 14027071633) (lf 1008889887871205400) (lf 14027071633) (lf 14027071633)) (node (lf 3288670225) (lf 1035927976967716918) (lf 3288670225) (lf 3288670225)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (lf 17248821441)) (node (node (lf 1269787) (lf 8486421093999130017820) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 8486457142587358347328) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321435) (lf 1130534363252768862) (lf 15101321435) (lf 15101321435)) (lf 3277119)) (node (node (lf 88521357631641) (lf 1116998268757737512) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670172896167502018) (lf 1008922873220038740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 882806691967041556) (lf 127008828350631) (lf 127008828350631)) (lf 3539327))) (node (node (node (lf 1663115) (lf 702645111867277336) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130517865746268182) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 8781695128555888640080) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 6715389547731715719196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939732) (lf 136352864600136) (lf 20669939732) (lf 20669939732)) (node (lf 1745097) (lf 1130514568553513002) (lf 1745097) (lf 1745097)) (lf 3178765)) (node (node (lf 1946378261) (lf 981870489130188828) (lf 1946378261) (lf 1946378261)) (node (lf 106115691389105) (lf 8412634141893413404744) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821409) (lf 8191020978444014092300) (lf 17248821409) (lf 17248821409)) (lf 3195211)) (node (node (lf 8265006124671490523280) (lf 1026937269984591912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503843527) (lf 1117012562409242714) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 6494019608349008805910) (lf 66527500754985) (lf 66527500754985)) (lf 109960491499560)))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 8456585256) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 1130485979237498892) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 6494019613846566944800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 7084369463003828371480) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 864791192469504054) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1130494776672829472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943)) (node (node (lf 10256632912558071889926) (lf 109961632350236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322647) (lf 14630600794) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087627) (lf 134704134553680) (lf 6376087627) (lf 6376087627)) (lf 3277083)) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 954875279644983372) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 8781442889593360089100) (lf 128108474425541) (lf 128108474425541)) (lf 3359079))) (node (node (node (lf 1155205) (lf 981890277923356679) (lf 1155205) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 1130534357749841932) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 8781587015776552484896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 864774699795087384) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8265123229802647207990) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 134702523777060) (lf 14295916739) (lf 14295916739)) (lf 2105589)) (node (node (lf 10805780631) (lf 8486367050803601473564) (lf 10805780631) (lf 10805780631)) (node (lf 1116998273120780440) (lf 16644030584) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794709) (lf 1130525565549002822) (lf 794709) (lf 794709)) (lf 3391789)) (node (node (lf 35736342749209) (lf 14630469672) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 1035940072937799756) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 7231844334202947633172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424633))) (node (node (node (lf 13422952580) (lf 1035951068926492768) (lf 13422952580) (lf 13422952580)) (node (lf 1333122667527872550) (lf 918828889097732140) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1062963875027697804) (lf 1130531059751780372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 936849889374634032) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 83571340296216) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 116561118134336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 1130512369261789222) (lf 1728711) (lf 1728711)) (lf 3219847)) (node (node (lf 10404368998033136959498) (lf 8043735265026314502172) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 981890278997311552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 5682263784414951669772) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961)) (node (node (lf 88521223381137) (lf 1026930672914726952) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412670172896167501956) (lf 1035944469642133588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 7305793440084505690132) (lf 135805189808295) (lf 135805189808295)) (lf 10200743947))) (node (node (node (lf 80999653353768227677749252) (lf 819738698689347608) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 1026915281496997932) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 1130534358420930582) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 5704458261) (lf 7822194192156302082076) (lf 5704458261) (lf 5704458261)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 1130531061228175402) (lf 2040033) (lf 2040033)) (lf 3162383)) (node (node (lf 88521223397525) (lf 9150593952646429409308) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 954873079279550536) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 8559964867118130970636) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 2886000675) (lf 116556688949288) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 9150612004428334268512) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 8781442895090918227990) (lf 66527500738633) (lf 66527500738633)) (lf 116553870016523)))) (node (node (node (node (lf 1204363) (lf 15033171975) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1130493675819008012) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 8781442900588476366880) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 112160387203096) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 138001058627616) (lf 114912724066449) (lf 114912724066449)) (lf 206716307161192)) (node (node (lf 10268893331) (lf 123155772080156) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 138004682702958) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 10805829787) (lf 12214255656) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 981896876067078220) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1044936278015803404) (lf 128108474179749) (lf 128108474179749)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 981896878281670732) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 8265006130714777223212) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448843) (lf 1103472078591655956) (lf 5436448843) (lf 5436448843)) (node (lf 131407076245678) (lf 828759099465662500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187981) (lf 8486457120597125791768) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715651750) (lf 9150566945342316298294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1130512369127571492) (lf 1728659) (lf 1728659)) (lf 2007229)) (node (node (lf 10805780629) (lf 7822320292945868685340) (lf 10805780629) (lf 10805780629)) (node (lf 12684992669) (lf 7822338327135587500096) (lf 12684992669) (lf 12684992669)) (node (lf 696349) (lf 1130517869235929162) (lf 696349) (lf 696349)) (lf 3244337)) (node (node (lf 35736342700049) (lf 16643981352) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342661) (lf 8486484175180238897236) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643239) (lf 8560009907512451268628) (lf 128108608643239) (lf 128108608643239)) (lf 3539321))) (node (node (node (lf 1138699) (lf 125352782102539) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 8412670155297269645356) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 1130493676490096662) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 1044942878038360132) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 864776894657396764) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 12885770304) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023623) (lf 1103509463195516966) (lf 2023623) (lf 2023623)) (lf 3285391)) (node (node (lf 711654513434574986) (lf 954848890023739420) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935485086) (lf 9150593972437638709312) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332689952801) (lf 6272559594774731063308) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 123705863938193) (lf 981896874993221672) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736542807803314182) (lf 8412724223781565628506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 8781587009179482718228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 864776894657298439))) (node (node (node (lf 112710479126669) (lf 954846689523728408) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 105565330604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130496975293464602) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 117108525670547) (lf 774704904928591900) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 136353133035596) (lf 105015777091763) (lf 105015777091763)) (node (lf 2039961) (lf 1130507971886301232) (lf 2039961) (lf 2039961)) (lf 3293455)) (node (node (lf 720662262378037388) (lf 1035913683316555804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695649) (lf 1008916274808094792) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 7674566187574735667212) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 12013838499) (lf 1117012562409111592) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 123153758896224) (lf 13490512069) (lf 13490512069)) (node (lf 7047028777) (lf 1044936278686892054) (lf 7047028777) (lf 7047028777)) (lf 819749693805658119))))) (node (node (node (node (node (lf 155659) (lf 12214255623) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1117015860944044072) (lf 12013887651) (lf 12013887651)) (node (lf 1646791) (lf 125352782151780) (lf 1646791) (lf 1646791)) (node (lf 136904835899593) (lf 8781587010278994346006) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 1116976278524985368) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 123157516910646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 1130512368456482842) (lf 44535523156041) (lf 44535523156041)) (lf 8523800679)) (node (node (lf 702645114753925252) (lf 7822239228152575868956) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505339063) (lf 126458065109076) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852185) (lf 1103509463866605616) (lf 16711852185) (lf 16711852185)) (lf 3277079)) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 9150620998433449492552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 6494019602851450667020) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 873787397950750852) (lf 1138794) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 138001058463756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 7305766425083811184672) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 918834386655871030) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1130517866417356832) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018041)) (node (node (lf 1253401) (lf 10470015004) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 136354743648356) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331803290) (lf 1130525565012131902) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309863)) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1008918473831350348) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 8560226075896518934540) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 112158642372619) (lf 13221798021) (lf 13221798021)) (node (lf 126456052433063) (lf 8265042159511796252716) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082885) (lf 134702523645972) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 891813892429758502) (lf 7449747505) (lf 7449747505))) (node (node (lf 1450129) (lf 981868290106933272) (lf 1450129) (lf 1450129)) (node (lf 3288703017) (lf 1008906380545622070) (lf 3288703017) (lf 3288703017)) (node (lf 5704933397) (lf 1103509463061299236) (lf 5704933397) (lf 5704933397)) (lf 1720444884563640382)) (node (node (lf 1319065) (lf 8043699236229295472668) (lf 1319065) (lf 1319065)) (node (lf 69823350956087) (lf 8043735284817523802176) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 1130525566220091472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 87046200935750735069642768) (lf 1008911876090232872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 7231916391796985692180) (lf 128108608413863) (lf 128108608413863)) (lf 3383707))) (node (node (node (lf 1155211) (lf 7379400274593406222360) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 9150566939844758159404) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1130507970141470742) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1044957171689521246) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1026906483658653724) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1130507971483648042) (lf 14966907031) (lf 14966907031)) (lf 3482023)) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 7305577262904345001996) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 8264866511433774596240) (lf 112158642372648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127007486189767) (lf 9150612001129799385178) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274569) (lf 8560009908611962896406) (lf 7047274569) (lf 7047274569)) (lf 85770362912779)))) (node (node (node (node (lf 548883) (lf 100062672109579) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 125352782102568) (lf 3020202019) (lf 3020202019)) (node (lf 15638012101) (lf 136347898544234) (lf 15638012101) (lf 15638012101)) (node (lf 136355080077512) (lf 1044936278955327514) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7527046286980775231620) (lf 8412490000317058220056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 136351656640566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130531060154433562) (lf 6510223433) (lf 6510223433)) (lf 2040055)) (node (node (lf 1237015) (lf 819740901202378780) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711753881) (lf 134703329247300) (lf 16711753881) (lf 16711753881)) (lf 3162395)) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 828759097855049740) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 1032203) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 123156845821996) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 1130517865075179532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 7674737335355692335136) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 7527136356769936703512) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8412670160794827784246) (lf 16040468655) (lf 16040468655)) (node (lf 12470404363979179180050) (lf 1130494776941264932) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2105595)) (node (node (lf 10268893333) (lf 8043645193033766928412) (lf 10268893333) (lf 10268893333)) (node (lf 136352328261814) (lf 15436071014) (lf 136352328261814) (lf 136352328261814)) (node (lf 745557) (lf 1103509465208782916) (lf 745557) (lf 745557)) (lf 3195179)) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 9150611993433217990732) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 8559964871516177481748) (lf 61029942616103) (lf 61029942616103)) (lf 3252619))) (node (node (node (lf 13490135185) (lf 1035947770391609434) (lf 13490135185) (lf 13490135185)) (node (lf 57727649128487) (lf 8043699245025388494892) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 1103496267847827476) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317119488048) (lf 7010555475006696325162) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 14027202705) (lf 1026904285038542872) (lf 14027202705) (lf 14027202705)) (node (lf 4362477585) (lf 1035927978309894198) (lf 4362477585) (lf 4362477585)) (node (lf 14295802005) (lf 138001058676774) (lf 14295802005) (lf 14295802005)) (lf 141303889002688)) (node (node (lf 10404098780955983101962) (lf 918820093004709916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893667069982) (lf 954868681233039424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321375) (lf 1103512766159634536) (lf 15101321375) (lf 15101321375)) (lf 3309887)) (node (node (lf 106113677910173) (lf 105561572507688) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 1026937270387376212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 936849887495585812) (lf 135805726941383) (lf 135805726941383)) (lf 702645106632753159))) (node (node (node (lf 1155085) (lf 9150287705672744402968) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1008900882987483180) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130525562327777302) (lf 7449862223) (lf 7449862223)) (lf 2056403)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 169328146415636) (lf 13422805064) (lf 169328146415636) (lf 169328146415636)) (node (lf 2040021) (lf 1130517867088445482) (lf 2040021) (lf 2040021)) (lf 3195149)) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 9150503904843137646664) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345375905) (lf 8559955859918876213260) (lf 141302345375905) (lf 141302345375905)) (lf 3260747)) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278210) (lf 119855224012890) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8121032805) (lf 8781415873493153955862) (lf 8121032805) (lf 8121032805)) (lf 112155286634503)))) (node (node (node (node (lf 1204357) (lf 13691347020) (lf 1204357) (lf 1204357)) (node (lf 6778331173) (lf 7822239236948668891180) (lf 6778331173) (lf 6778331173)) (node (lf 1712329) (lf 1130488178260787212) (lf 1712329) (lf 1712329)) (node (lf 1630363545429098538) (lf 8781415878990712094752) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 819738703521300504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 7527172402059630149686) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 1130496975696117792) (lf 114912858317001) (lf 114912858317001)) (lf 2023607)) (node (node (lf 10256632915856673923078) (lf 112160655638556) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135801968320663) (lf 136354072559706) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586635) (lf 138002669437008) (lf 6107586635) (lf 6107586635)) (lf 3293467)) (node (node (lf 4228112407) (lf 94565113888808) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 882806691430170636) (lf 130307497681093) (lf 130307497681093)) (lf 3424615))) (node (node (node (lf 1220741) (lf 105561572507655) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 11543756844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982089117834) (lf 1130485979774369812) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 8560289137286418513952) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 900803496814116888) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 8412697182392592056374) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 138001058660388) (lf 14295916691) (lf 14295916691)) (lf 2105581)) (node (node (lf 12416393367) (lf 864776897476165660) (lf 12416393367) (lf 12416393367)) (node (lf 136352328261784) (lf 7527172407557188288576) (lf 136352328261784) (lf 136352328261784)) (node (lf 794701) (lf 1103509465343000646) (lf 794701) (lf 794701)) (lf 3457325)) (node (node (lf 35736342732825) (lf 15033172008) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 112158642618444) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 7305631310497920057364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251))) (node (node (node (lf 13423018116) (lf 123152416636939) (lf 13423018116) (lf 13423018116)) (node (lf 1333122667527872548) (lf 918828890439909420) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1062962225558880396) (lf 1130534358286712852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 1044936280431722544) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 774704900767809564) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728663) (lf 1130514568285077542) (lf 1728663) (lf 1728663)) (lf 3227907)) (node (node (lf 120407194837147) (lf 8265096193911231774748) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 981890280339488832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 106113677893785) (lf 1035937872303685672) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 1035944470984310868) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7674737328758622568468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 10469212167))) (node (node (node (lf 81000833945388945089052676) (lf 10200875032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 1035922479409578028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1130491477735243802) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 5704491029) (lf 8043555121041219354652) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578662) (lf 125358016593996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843353) (lf 1130534359763107882) (lf 1843353) (lf 1843353)) (lf 3211535)) (node (node (lf 88521223397517) (lf 1008892086894460956) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557105825) (lf 954873080621727816) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 8781325796003048243212) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 3422904355) (lf 1008926169741606952) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 1026943868799320160) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 855785094336987158) (lf 66527500738601) (lf 66527500738601)) (lf 119856096297000)))) (node (node (node (node (lf 1335435) (lf 15033524320) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 8486322023603420708908) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 855785095008075808) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8043699250522946633782) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130507970812559392) (lf 123709085556881) (lf 123709085556881)) (lf 25233924214)) (node (node (lf 12282175639) (lf 125354795368476) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 15033253984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1130511271360757822) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 10805829783) (lf 900819985864507432) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 9150566957436944203852) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1071957875780075532) (lf 130307497435301) (lf 130307497435301)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 1008918473160097799) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 8412580083304722071596) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1130493676355878932) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040706222) (lf 8560081973902582349860) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805715085) (lf 954846691000483864) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 981884782781349942) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130514568150859812) (lf 14698569923) (lf 14698569923)) (lf 1941693)) (node (node (lf 12416393365) (lf 8265042150715703230492) (lf 12416393365) (lf 12416393365)) (node (lf 105565801250972) (lf 8043699256020504772672) (lf 105565801250972) (lf 105565801250972)) (node (lf 630813) (lf 1130525565817438282) (lf 630813) (lf 630813)) (lf 3375413)) (node (node (lf 53328528744465) (lf 1032232) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377215173) (lf 981901274113589332) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726957799) (lf 828752501322055700) (lf 135805726957799) (lf 135805726957799)) (lf 3187075))) (node (node (node (lf 106507) (lf 702645107438092312) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 954857686116761644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1130494776001740822) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 1044943977549987910) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 918820090991149084) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 136352327729216) (lf 105564995944592) (lf 105564995944592)) (node (lf 1630359) (lf 1130531060959739942) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 981871590655615114) (lf 9150539909450900865052) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 1008911878103760960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510223393) (lf 6493920523659648335884) (lf 6510223393) (lf 6510223393)) (lf 3162439)) (node (node (lf 123708011454621) (lf 1008918473160097832) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106405347334) (lf 1008926170412744794) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 8560289130689348747284) (lf 1908841) (lf 1908841)) (lf 864776899690758172))) (node (node (node (lf 112711552868493) (lf 1008889885857480728) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1130500273828397082) (lf 14966972615) (lf 14966972615)) (lf 2007253)) (node (node (lf 86321931657349) (lf 774704906270769180) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 13691240524) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 1130512369932877872) (lf 15101239497) (lf 15101239497)) (lf 3326223)) (node (node (lf 846764701413228692) (lf 1035913684658733084) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197630113) (lf 9150593976835685220424) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 8560009903114404757516) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 15235063971) (lf 119855223881768) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 1117015861346893920) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 8560172038198548529174) (lf 66527500509225) (lf 66527500509225)) (lf 819749693805658123))))) (node (node (node (node (node (lf 286731) (lf 12214951990) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 123153758814248) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 1117019159479009382) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093924) (lf 8560289131788860375062) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 6346382602072256233604) (lf 83571339755544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 1130514567479771162) (lf 5436465225) (lf 5436465225)) (lf 8523800631)) (node (node (lf 954848893111279762) (lf 8043600157037493141532) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101717107859607) (lf 14227947604) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 1130534360165761072) (lf 16711950537) (lf 16711950537)) (lf 3293463)) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 8043735291414593568844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 828755799320117260) (lf 55531981545509) (lf 55531981545509)) (lf 3514795))) (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 112161729380396) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735147) (lf 7674701306558673305632) (lf 8523735147) (lf 8523735147))) (node (node (lf 1695903) (lf 10201415704) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 918834387998048310) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1130525562998865952) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712016057)) (node (node (lf 18143619768341) (lf 7379562406379015110684) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297241) (lf 15301853284) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126020317460381850) (lf 1130531062570352702) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326247)) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9150593979034708475980) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 8781587004781436207116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3482023))) (node (node (node (lf 188423) (lf 981901273039798279) (lf 188423) (lf 188423)) (node (lf 1035927981531652258) (lf 900814490588217388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 138001058529300) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 1044936279760633894) (lf 7047094321) (lf 7047094321))) (node (node (lf 1712273) (lf 8412724187497681911832) (lf 1712273) (lf 1712273)) (node (lf 4362477613) (lf 1026920777712959542) (lf 4362477613) (lf 4362477613)) (node (lf 5704818709) (lf 1130534359360454692) (lf 5704818709) (lf 5704818709)) (lf 1720444884563509310)) (node (node (lf 12416458905) (lf 8265060165114212745244) (lf 12416458905) (lf 12416458905)) (node (lf 69823350956063) (lf 8265096213702441074752) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 1103509466014089296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 1026926274868150312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 1008922871877861460) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 8781442893991406600212) (lf 131407143526599) (lf 131407143526599)) (lf 3408255))) (node (node (node (lf 1269899) (lf 8412417942723020161048) (lf 1269899) (lf 1269899)) (node (lf 95668988559498) (lf 981879285223211052) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1130512368188047382) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1071984267011932264) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 85769020833820) (lf 12013756563) (lf 12013756563)) (node (lf 100067571941522) (lf 125357748158536) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108007568218308758) (lf 1130511270018580522) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3514795)) (node (node (lf 18143888236557) (lf 981870487788011548) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 8043699260418551283784) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 7453151215494289850380) (lf 141302345490593) (lf 141302345490593)) (lf 3342663)) (node (node (lf 8265006124671624773784) (lf 981901273039798312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503794375) (lf 1035947768177016922) (lf 15503794375) (lf 15503794375)) (node (lf 7047274537) (lf 828752501456273430) (lf 7047274537) (lf 7047274537)) (lf 327687)))) (node (node (node (node (lf 548899) (lf 100064014286859) (lf 548899) (lf 548899)) (node (lf 6778298403) (lf 126450951569448) (lf 6778298403) (lf 6778298403)) (node (lf 1646789) (lf 1103463281961631756) (lf 1646789) (lf 1646789)) (node (lf 61030076801067) (lf 828752502127362080) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253969) (lf 774702707247513624) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 12214845494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1130534358689366042) (lf 53331750363153) (lf 53331750363153)) (lf 16712130743)) (node (node (lf 84022336846697872777953286) (lf 819740902544556060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 125358956118106) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867118911640) (lf 134703463465030) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195163)) (node (node (lf 2080595991) (lf 981879282806915112) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 954875278302806092) (lf 5570601027) (lf 5570601027)) (node (lf 1603336999258325028) (lf 7231916387398939181068) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 954868679756480519) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 125355869110316) (lf 56628540203047) (lf 56628540203047)) (node (lf 927853687049044106) (lf 1130525561656688652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 8781541979780278698016) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 7822284261949826400280) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 954863183674900534) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1130496975964553252) (lf 1745107) (lf 1745107)) (lf 2056429)) (node (node (lf 101715094462613) (lf 8265006121918684200988) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 16643981418) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 745549) (lf 1130514570432561222) (lf 745549) (lf 745549)) (lf 3260715)) (node (node (lf 8191210140627843104918) (lf 13690830888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 1026932873683042380) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903)) (lf 3375481))) (node (node (node (lf 10201727108) (lf 119856096428122) (lf 10201727108) (lf 10201727108)) (node (lf 57727649128485) (lf 8265060173910305767468) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062963875027697860) (lf 1130525562193559572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 8560081977201117233194) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1026904286380720152) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 100064014712886) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 1130507971215212582) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070564040734) (lf 954868682575216704) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967070927) (lf 1130534363923857512) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 123705863954589) (lf 918844280247222312) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 9150611997831264501844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 1044936278552674324) (lf 135805726941351) (lf 135805726941351)) (lf 702645106632753163))) (node (node (node (lf 24740152582149) (lf 702645113209454616) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1103509462121775126) (lf 14027448523) (lf 14027448523)) (lf 2056371)) (node (node (lf 1946361877) (lf 7379472334386467536924) (lf 1946361877) (lf 1946361877)) (node (lf 20669825044) (lf 116561923440716) (lf 20669825044) (lf 20669825044)) (node (lf 1745049) (lf 1130525563669954602) (lf 1745049) (lf 1745049)) (lf 3244301)) (node (node (lf 2214830101) (lf 8486511165991677591580) (lf 2214830101) (lf 2214830101)) (node (lf 141300197744825) (lf 918844283602698312) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564843680) (lf 8781316788803793485836) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293515)) (node (node (lf 2617548835) (lf 116555346772008) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 7231916392896497319958) (lf 7047258185) (lf 7047258185)) (lf 112155286634507)))) (node (node (node (node (lf 1335429) (lf 14228217940) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 8043600165833586163756) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 1130491476795719692) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545428901930) (lf 828759099197227040) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 105563317338136) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1130500274231050272) (lf 123709085573325) (lf 123709085573325)) (lf 2039929)) (node (node (lf 10256632915856606773254) (lf 116558702215196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 14630764634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 138003608961118) (lf 6107521051) (lf 6107521051)) (lf 3178785)) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8412697194487219961932) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681061) (lf 891813890684928012) (lf 130307497681061) (lf 130307497681061)) (lf 3457383))) (node (node (node (lf 1351813) (lf 954873077803057159) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 7379562415175108132908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130488178797658132) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 828755800930730020) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436088337) (lf 918817895323631640) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 8486484158687564480566) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 1130507971080994852) (lf 1794259) (lf 1794259)) (lf 2105533)) (node (node (lf 1253527) (lf 864776898818342940) (lf 1253527) (lf 1253527)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 794653) (lf 1130531063107223622) (lf 794653) (lf 794653)) (lf 3178801)) (node (node (lf 53328528777241) (lf 15301640232) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 7453205263087864905748) (lf 131407277777123) (lf 131407277777123)) (lf 3473785))) (node (node (node (lf 13423018128) (lf 123153758814219) (lf 13423018128) (lf 13423018128)) (node (lf 1400875) (lf 8043735273822407524396) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 1130488178931875862) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666396739890462770) (lf 8781695110963702595632) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 819740897712603164) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 123158187999296) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827015) (lf 1130517866820010022) (lf 1827015) (lf 1827015)) (lf 3252619)) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550638) (lf 8412724209487914467392) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338129) (lf 6051198665889813790732) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 123705863938201) (lf 1117002666804314152) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027628456416746422278) (lf 116556689129556) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394278) (lf 8781541973183208931348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10469212171))) (node (node (node (lf 81000834017446539126980612) (lf 864774695634141208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1035922480751755308) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130493676758532122) (lf 13893198023) (lf 13893198023)) (lf 9224480056518695862450)) (node (node (lf 86321931657363) (lf 8264916049926136627228) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 126457528238156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 134702523875376) (lf 2040009) (lf 2040009)) (lf 3244303)) (node (node (lf 86322065875085) (lf 1026906484061798428) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 8265123239698251857992) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7674539165976971395084) (lf 7181492323) (lf 7181492323)) (lf 3277139)) (node (node (lf 11208532131) (lf 1026940568519524392) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 1035951066711900256) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 891813891356016662) (lf 8121032777) (lf 8121032777)) (lf 125353654517800)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 819749697295401004) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 882806692772347936) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 119856968712216) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 8265060179407863906358) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 1130511269347491872) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 25233924200)) (node (node (lf 12282159251) (lf 126454307012636) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 136354475212896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1130512370872401982) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 12819112095) (lf 918834384642424872) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 981896877409255500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 8560172032700990390284) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1008918473160097803) (lf 13221601413) (lf 13221601413)) (node (lf 100067236438178) (lf 864785693569187884) (lf 100067236438178) (lf 100067236438178)) (node (lf 42336231399437) (lf 1130494775867523092) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1044936279626416164) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 8412724203990356328502) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 1103496268921569316) (lf 14698569875) (lf 14698569875)) (lf 1153058959936815292)) (node (node (lf 1253525) (lf 900805694495195164) (lf 1253525) (lf 1253525)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103509465611436106) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 53330676293657) (lf 900825483422728232) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 9150566961834990714964) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 8560027921910960783380) (lf 131407277777095) (lf 131407277777095)) (lf 3219847))) (node (node (node (lf 221195) (lf 6346382606463792283672) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 954857687458938924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 1130496975025029142) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1071965575314260038) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 954848888546983964) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 12885934144) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1130534359494672422) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 981870491076804746) (lf 954848891365916700) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015575691422) (lf 1026926275271098432) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 828743704692031500) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)) (node (node (lf 123708011454617) (lf 1026932871938015272) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 9150593986731289870426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 8781695095570539806740) (lf 7047274597) (lf 7047274597)) (lf 900805692213133319))) (node (node (node (lf 95118293049477) (lf 1026904284635398168) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 112162400469046) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 138001058578458) (lf 16040714439) (lf 16040714439)) (lf 8523817079)) (node (node (lf 117108525703317) (lf 100066027552796) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239449) (lf 1130514568956166192) (lf 15101239449) (lf 15101239449)) (lf 3162391)) (node (node (lf 846764701413228684) (lf 85770363551772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7121298999747529801888) (lf 1008916276150272072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 8781370831999322030092) (lf 15504007363) (lf 15504007363)) (lf 3293535)) (node (node (lf 11476983971) (lf 1026943867054456872) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 1035953265735155812) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835916005) (lf 8781532967083465801750) (lf 136904835916005) (lf 136904835916005)) (lf 11543085063))))) (node (node (node (node (node (lf 548875) (lf 918834388870463542) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1035953265466703912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 126452293779558) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542600) (lf 828750302701420570) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7526974222789667537028) (lf 94568200896536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 126456051843126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 1130517866014703642) (lf 5436448841) (lf 5436448841)) (lf 7986798647)) (node (node (lf 954846693886673028) (lf 8264961085922410414108) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101141145) (lf 134702926594110) (lf 15101141145) (lf 15101141145)) (lf 3326231)) (node (node (lf 2214846487) (lf 900814488306286632) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 8265096220299510841420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 8560054939110678544396) (lf 57731139018789) (lf 57731139018789)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1130512367516958732) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 8191237162221244547104) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695919) (lf 136349643374616) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 1103509462792863776) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9445854497302812360888)) (node (node (lf 153933775577108) (lf 7527136358968959959068) (lf 153933775577108) (lf 153933775577108)) (node (lf 136902151184537) (lf 15435907174) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956382669815962) (lf 1130534361105285182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424553)) (node (node (lf 12819095703) (lf 100064014286888) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1008918475173527628) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8560289126291302236172) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 319495) (lf 116557561544788) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 900814491930394668) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 1130507970007253012) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337872) (lf 1071957877524906022) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 11879587985) (lf 9150593950447406153752) (lf 11879587985) (lf 11879587985)) (node (lf 4362477609) (lf 1026920779055136822) (lf 4362477609) (lf 4362477609)) (node (lf 1531270608053633044) (lf 1130496976098770982) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018049)) (node (node (lf 1515673) (lf 8412634117704157593628) (lf 1515673) (lf 1515673)) (node (lf 69823216672815) (lf 8412670166292385923136) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357382577569822) (lf 1130534362313244752) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244351)) (node (node (lf 87046201075363972919787536) (lf 105560230330408) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 855785094202769428) (lf 131407143526567) (lf 131407143526567)) (lf 3441023))) (node (node (node (lf 1400971) (lf 8486204919017992585240) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130514567211335702) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8781541999571487998020) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 85770363011100) (lf 14161240211) (lf 14161240211)) (node (lf 20669939748) (lf 13422641224) (lf 20669939748) (lf 20669939748)) (node (lf 1843413) (lf 1130512369530224682) (lf 1843413) (lf 1843413)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 8265060189303468556360) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101206689) (lf 7674512144379207122956) (lf 15101206689) (lf 15101206689)) (lf 3457353)) (node (node (lf 8265006124671624741008) (lf 1008922871206674472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503777987) (lf 1035947769519194202) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 8560027923010472411158) (lf 66527500755017) (lf 66527500755017)) (lf 109955994943499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 1117019159478976552) (lf 3020234789) (lf 3020234789)) (node (lf 15638012101) (lf 1130484879725854732) (lf 15638012101) (lf 15638012101)) (node (lf 61030076604459) (lf 8560027928508030550048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 864791191127326774) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1130493677161185312) (lf 5436416017) (lf 5436416017)) (lf 2023655)) (node (node (lf 10256524826167014998022) (lf 105563585773596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 138002266783818) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 4228112411) (lf 1008900880973791272) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727093284) (lf 8560081960708442816524) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 954868679756480523) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 11543593004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 1103509461450686476) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523735087) (lf 8560226086891635212320) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 8412580072309605793816) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 954863185017077814) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1130500274499485732) (lf 14698586323) (lf 14698586323)) (lf 2056381)) (node (node (lf 10805780631) (lf 8412580074508629049372) (lf 10805780631) (lf 10805780631)) (node (lf 136351858475160) (lf 1032298) (lf 136351858475160) (lf 136351858475160)) (node (lf 745501) (lf 1130517868967493702) (lf 745501) (lf 745501)) (lf 3309867)) (node (node (lf 1318945) (lf 14227767336) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1035940071595622476) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 828750302298767380) (lf 61029808136231) (lf 61029808136231)) (lf 3408249))) (node (node (node (lf 109961364504708) (lf 1026943867054456839) (lf 109961364504708) (lf 109961364504708)) (node (lf 10920940892388331929636) (lf 8412634126500250615852) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 936861435992506508) (lf 1103509461987557396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 1044936280029069354) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1035911485635477528) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (lf 3195139)) (node (node (lf 10404368998033204142090) (lf 918820094346887196) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691372719) (lf 8265123235300205346880) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 5534689831825006821388) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 106113677910169) (lf 954873077803057192) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670170696942895236) (lf 1026937271729553492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 8560145015501272629268) (lf 131407143297191) (lf 131407143297191)) (lf 10200743943))) (node (node (node (lf 42334217805837) (lf 774702701744554008) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1130531059885998102) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 46731190542357) (lf 7527046286976412385308) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 1103509463463952426) (lf 1843401) (lf 1843401)) (lf 3293453)) (node (node (lf 1946329101) (lf 1008892085552283676) (lf 1946329101) (lf 1946329101)) (node (lf 106115691323553) (lf 8265096218100487585864) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 2885984291) (lf 1117009263874179112) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1026943867457142880) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258153) (lf 7674638250666331865110) (lf 7047258153) (lf 7047258153)) (lf 112159514787880)))) (node (node (node (node (lf 1597573) (lf 14630871130) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8264961094718503436332) (lf 125905692565667) (lf 125905692565667)) (node (lf 1908937) (lf 1103472078054785036) (lf 1908937) (lf 1908937)) (node (lf 1630361895557480490) (lf 7231916398394055458848) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 900819989488533558) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 134702523744288) (lf 123709085556937) (lf 123709085556937)) (lf 206716307161192)) (node (node (lf 100615582834835) (lf 119857237147676) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 125359358771296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 134705745166440) (lf 52232909905995) (lf 52232909905995)) (lf 3211553)) (node (node (lf 6375858207) (lf 94566456066088) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 936849886958714892) (lf 125909316706469) (lf 125909316706469)) (lf 3391851))) (node (node (node (lf 1613957) (lf 981896874993221639) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 7822284272944942678060) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 1130491477332590612) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902830) (lf 8560054952304818077732) (lf 16040902830) (lf 16040902830))) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 981884781439172662) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1103489671851704356) (lf 1728707) (lf 1728707)) (lf 2007277)) (node (node (lf 12416393367) (lf 7527172387765978988572) (lf 12416393367) (lf 12416393367)) (node (lf 12953559197) (lf 900825485704495168) (lf 12953559197) (lf 12953559197)) (node (lf 696397) (lf 1130534361642156102) (lf 696397) (lf 696397)) (lf 3211569)) (node (node (lf 53330676293661) (lf 868392) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 8412697198885266473044) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643271) (lf 7674566191972782178324) (lf 128108608643271) (lf 128108608643271)) (lf 3506553))) (node (node (node (lf 109961364504708) (lf 125351439925259) (lf 109961364504708) (lf 109961364504708)) (node (lf 58827026571307) (lf 8265096202707324796972) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1130491477466808342) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1044939579503476798) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 10469310492) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 125357211287616) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826967) (lf 1130525563401519142) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 120407194820755) (lf 8486457122796149047324) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935550622) (lf 1008911876761583680) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338081) (lf 6124985642184786214924) (lf 6510338081) (lf 6510338081)) (lf 3178821)) (node (node (lf 106113677893777) (lf 954875276826345512) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1117009264277127252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7674755343157132083220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10470121500))) (node (node (node (lf 95118293082253) (lf 918817891967893528) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 94566456573996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1130494776270176282) (lf 14966972619) (lf 14966972619)) (lf 2040053)) (node (node (lf 117108257235091) (lf 8412490002516081475612) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 13691076684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1646745) (lf 138001058758704) (lf 1646745) (lf 1646745)) (lf 3260687)) (node (node (lf 88521223348365) (lf 1026906485403975708) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 981894677043822664) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 11476967587) (lf 119853881704488) (lf 11476967587) (lf 11476967587)) (node (lf 1477237857751474244) (lf 1035951068054077536) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8121032745) (lf 936849887629803542) (lf 8121032745) (lf 8121032745)) (lf 8456044555)))) (node (node (node (node (lf 1597587) (lf 15435874315) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 819749698637578284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307430383788) (lf 1044936279357980704) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433739) (lf 123155503644696) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 8412634131997808754742) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 1130512368859136032) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303956300009)) (node (node (lf 12282224791) (lf 10469851164) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 15033417824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1130514569895690302) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227943)) (node (node (lf 14966595743) (lf 954863182198259752) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 7674737324360576057356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 1008918476045942860) (lf 11074183301) (lf 11074183301)) (node (lf 126455515504802) (lf 9150449846254446313516) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 1130496974890811412) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944145) (lf 8560199067492894195748) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026940557) (lf 954846692342661144) (lf 14026940557) (lf 14026940557)) (node (lf 4362477615) (lf 1008906379203444790) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 1130517866685792292) (lf 1744981) (lf 1744981)) (lf 69826438225983)) (node (node (lf 12416393365) (lf 900805695837372444) (lf 12416393365) (lf 12416393365)) (node (lf 35738356211759) (lf 918839884214009920) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 1130531063375659082) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 53330676293649) (lf 918839882200645672) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 981901275455766612) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 6494019607249497178132) (lf 131407277777063) (lf 131407277777063)) (lf 3416479))) (node (node (node (lf 352267) (lf 85772107743256) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 8265123224305089069100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1130500273559961622) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1044946176573243466) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 981870486713860124) (lf 10403111059) (lf 10403111059)) (node (lf 450611) (lf 112163608428616) (lf 450611) (lf 450611)) (node (lf 14967005383) (lf 1130500274902138922) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 981871590588432522) (lf 8265123215508996046876) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 1035933475868033088) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 7010429357724455305228) (lf 15101321425) (lf 15101321425)) (lf 3227975)) (node (node (lf 123708011454609) (lf 112157300195368) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 1008926171754922074) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 8559982887014198624278) (lf 66527500755045) (lf 66527500755045)) (lf 85769020735495))) (node (node (node (lf 112710479093893) (lf 1035911484024356888) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 116560447045686) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 117108257235077) (lf 7379517370382741323804) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711852233) (lf 1130517867491098672) (lf 16711852233) (lf 16711852233)) (lf 3211543)) (node (node (lf 846763051944411276) (lf 1116978477951549468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 8486529204579442917448) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 828752500785184780) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 12013854883) (lf 1035951066443415592) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 9150621013826612281444) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 8560199059796312801302) (lf 128108608659657) (lf 128108608659657)) (lf 94567328989228))))))
set_option maxRecDepth 524288 in
private def p28307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c777808f05661c6c1428f1783fa099238dc08f0e363462782c5a707b91c6e1b482ff06a9023e7778cc50ed63ccc66e808f0492353401886d9882e0142047ceef198a33740f680470f46099c35786ad0db2023404781831e0a32a47958d05050a0abc1ae835905de0d7c38d46d99dde331466e81ed008e1dac0318f330f463cfc68282a904ee33cc02f82990db23c5c1ae82ef045e1c7c3d586f50152115c0494f178f461dac13b8cf30532017c02381ab1a923bd404986f50daa1c7c78082ef1e2d1b6666e87a30ed63cfc682827719e60a6477786690cda081c7958ca9198a07b40318f33016a351c0188f41034e068c6388c8d01aa1b6478bcf1706a91b6602382ef045e1c8402686d902461c0c0864f41855219b433586690cc20d741ac80a906d211b42378e91009a0c6c1ce81171d593cfe7778cc519ba07b43b580630f46099c35786ad05760a141578265003a3c6c646805d1e7e3cf40598ca91e3a346279fc2af0ed6018c79984571dea02a40d58d489e7b0a4c02380930e6a1bd41af86d506aa1c7c177822e9e730634086417382e63c9a78fc5ff04413bbe777876b00763ccc026471b859a1c6c117476b8ed6027479e476b98621e8c79b8f2b195202b4154805b0d5e1ab479c8cf305161dac79e81ab034e068c6a48c71191a059478f8123024a3cfa78fc0d5008a3bd47828f1f01260a6466e823d05de043437f86d10e1a052a79ec7a31e6e0aa479e4f3f98a600fc75d476b8f463cdc154876b1e7b3c5c1ac476b98621e8c79b8f2b1952007478d8c8d02ca3ce467986af0d5a0a2c0fa8cdd0532011c01080ad1e0a016c35480a50356069c2198d4918e2350477a80d50a321daa79dc7bd0e193ce661887a31e6e3cac65480ad1e0a0aa402d82670d5209d41328cc5003a00840148f1b191a059403886e90d9a1c2c79c8359014a06ac0d384331a9231c46a080d50a32053279cc7a31e2e3cde35786ad1e6b0a241468067055e3cba799c7a30d5e1ab404a809701320d6416880b905123cc61468f2f83ee09923adc7bb0eb53cb604986f50daa1d7c1ea476b829a024c38687bd0de500060a6870d0e221b4436c86f30ed6024c00084209e570674154836f06b11e8e3d18d189e531c443ce876a84af0354022805f0d523c7c0498257165e052c588870b0a7e1b340e1c71503853c7e06a80451e3d3ba635786ab1dd13c9e3548f2580ca056a77dc6af0d560d541ae82a9070d1e8e77d8f1d0f4634141b48359012e0b4a78ec19d06d60d623d1c22519e61e8c1348cc504d63c746184f2381aa3c860498f1f8dea1b54380810e9e3b00ec03186af0172086c042804d003a04ec0bd8f1b83463b6277dc099013e089467987a3055234141348cc504d630c401d8085014600ec10d801d1db23bec78cc13b00993c46381879d0e413bee3578ea102f51e8e78c8d1906d2341477d89830f460874662824719ba3c4417f835c9e333bec1ac8f1193061e8c15982a919ba3414123821d19893bee354866b0cc206ac0d381a31a923bec7884f1786d23462112c06704493c5605a8d469e2711142174ea980d23aa236ec6dd0e453c466a08f0f9d6e1392786c1411e1700c402647978f7e1e5a784c72301261b7437c4eff8d523bfa112c2af04c1087610e801504493c1e180836b06a93c160c186a9030a061c6468c711e07019477f4f0183e208ba77fc0df02bd1cd616680930e6a1eec3784efd8d5202dc16687350d9a1bc4049845908b63bca77dcc8d0d523be628c8a289def00e40424ef58d52119c2318ef39a6e3adc6a04ef1828e0132777c1471a313bb604b809906b93bae0fa823c8f471ab433486591dca3bac20b840d0b391b8e37187a29dd71abc355805300a2051c0a180971dd302640618ee7870e0d62772c6ad0cd2196401a80370b453b8e01b80509dc339d434b4edf802e008410d4edd806e3a4276dc0b900a13b663548e7980ca057a1abc67d1cf10d561ab80a306a93b5e0ff82010ce91b9e37387c09dab046c18d407980f21152362c67d0d893b4e3d78ed18f7e1cf2370c7b10dc21d441b146e78dce1eb434d4ecf81d60ba2766c67d0d353b2e75580229d931a1436247458f861d12763c1d101fa05ea39fc73f06ca1b843a84ec58f821f0c39d470985be0ba2372c6e50e113b0e3d9873e9d83007400f85809d7f0b2c0dc836684bf0ab412f44a78c320f04226449d893a026c2534ebd8026007c1e544df89c6137c0744ebb8186013275cc41700a53ade0348475073210ca38dc71b0f761cd275ac3350d793ace0608139009d3ac63b08eaf8f3a1c0a2e0c3eb0b6e170433a4ead8142008a755c1f903f619d2754c47708653a9e06481430826013a752c0c1033604bc0f04ea388fe02a2750c0c10ef3050402641e98f761de20f2c1e9012e079274fc41500a13a762b18e9b88e2129274cc0c300a13a5e20780509d2b0dd416c4e938f761dc22b5c56b0d7910ae034839308553a2e2378e8a9d23031420480509d1f067c2b184710aa13a3623783ff07d510ae221846d08553a2e1ff84a49d130ce435e4e87866e1af2742c2b104c13a0e34c858b1d031ebc3c4c7bf0f1139fe30e86bc9cfb0374073817a9cf719f42eb85d90bb6188473cc6991cef1b0c73ac7ad1ce71f0c3e04e718d021a6a737c4b10966008a736c2c50c9539ae243848b1749) (ReplayFast.packedGroup 6 0x3cf615b81f11f0e3cf27c4c0a50c753e1e22b863a9e0f3e1415b8f1d0d5e1aa40c1835d06b20c041908f0700ca3b640ad801301b23dfc0c04f85945e023c3128a329f0732840c38c669f030c040904f6b82660c04776804c9e0f3dac62a818518ad30667838c1918393dfe05c804c9efb190c69c4eb9806a3ae27bdc55f0aa13de63548eb71a7203141ff8054888b11a4232845f08ae11147a68c291a720ffc76dc0311db53dbe3548ce91d6e339a786c7ab0e3d3c1e137826b1959333e3218ca2991f1abc0098031006a00cc78d8f37182a05f46478c3718e6059c137824711a51f7e099804c8dab04dc09086cd8026013202cc08f052e000466780590daa069c1808f0706aa0d741af809f014e0abc66386cd02660482366c42318ee32440c28f750d5e1aa400f80d7086630f40bd8cd302c6183c3ef8965012614643788cd70d9a154438a855303891b560008059199e023c3548c5b0daa061c0ca8c9119ae3a3c3d1c64319a9016602c805d00be31dc66381a30f45333e05580b31e1a324236ac00118b63dbc022808f1eea0a5c04986f50daa1c043af8ccf19220dac1aa82ef14d9333e0228f751ef2048c0928c3d0066014c201840d082e33446678cdb071216a41ee4f799ede3dde022810e9eeb1aa4232846919a63adc6684a6d808a29b2786c0af1e1a306a7b7c0cd01aa3dba7b9c0b701253dc62d585af1a693dbe78d8c769edb02941ae44458d5201a475b842f184e11146974f6b830e06346394c1984d23062759c0331d653da6566862b15911cf639e82e69ecf334c2d78d2c8dd71ef43754f65984e138c6164f638e3a3d863de872a9e273c4c38f4f5f83b60e1a7aec0471e513d6e0c28165012601cc7acc6f10f761ba27abc063006202124bdc62512f53d565958625164d3d4e3578f51009e04bc095817a9ea31abc018803302fd3d3e3128a749e9b11942348d2c8dbf1d9404986df0df53d2e37a80929e93190c6754f478f561d7a7a0c04700923342794c1f104613bfe67d8e9f8b5e32661c783dc8f473b64157801d04c91c6e354846508d233f475b8cfa8847019477f400180023cdc112808f08463384047800108460acc35786ab00be1c6c3d1838706aa0d64177830f012e060c0d581a318c232647948123024a01340198c449847320c75b8c848f471c6c047800108463cdc159819d06b20d74177830f0f46308a689c3f90b391ffe01a8e9e8f4731843d1818d01aa0114057826b053a017c3ff8d130152115c5364d13819229863218d128fff01a43ff860f1a1d1e8e63e8ed91e4e1dae00981d303ae013239bc7bd0e6d1c6e0478001084633da368c0330099108e79b822505661abc35482ff1e3a3bb41ae823d013a02940c181ab0346005401081eb03ea05f421984230da2325463d8c1f195e337c6808cfd02ca146413688f28da3011412b871b0ed61b44134826b18311dae14b8045197632846428d3b016611ac5308f23024a312238dc6af02fa1aa460e8cad18f2324c6748ced04de059428c88f28847069c04e82250f463172000c2b3000207d438d80010566023c35786ab0ed6108c0c181ab034e068c0ce838706aa0bbc7a04f1f9e3e024a77bcef701253d163d587009e83018c78b82571e8233da7a1c62511093d0601d804d02463ca614b8c61193231f402280d5016604347948f1f8e023c4e3d586f49def1bdc757810c88470acc3b5800103ea00ec03180a9047e19a433084230ba63bbe1f18050884707d42114a6d81261bd436a870102291bf63218c8688473c7c028425780ba017c63c40018002095a0bbc06302ee3bda1efc7bb0df9095e0188eee8003000435786ad0566018c78b8285011e19ac3348659012e060c0d581a703460674211805f053a3d04789823d047e0bfc018804d00a20224042812302c205ec07a802307560f7c2d1839d088a31f4536826904ae325405a8cfe94db084c536425784d2325462f8d0108d6095a536ca6d0c4a29c27a0ccaf18b231d46478cc1016611ac7918123024a30ec01c804c9e27023c15980631e2e0004211829d00be06740d181a70356060c04b86af0d5a0a143548f13192a31ec62f8d0108d600c40448f331e4602d467f844519fa3cfe307851913ed3c8e0228f229e67048c0264f13811e0acc0318f170002108c0f7819d0346069c0d58183014a1abc356828504d21c6c7894f2998c23454022846b01253c4e03186a90c86318468980450da23c4c6874ee785661c6e17f823c88470acc11e82ff19c1000635786ad0566018c78b8285011e1aa400a801d00423c6c7778097014a060c0d5819d01120214219817b086a058400081a70e35000600e8f1b03d6005435786ad05663c5c142805f053a3b9c022800114c231ec6808cfd01aa11ac28c860f08463ca40a647118f3a1c42530c2690da23c6468746d1853a017c35484650c1e298412d872b0da21bcc04980b318e614646524001995e31d46478cc11976035405980009ddf1abc35682b300c63c5c14286ab06b20d7417f876b070e02140e9804c9dcf1abc35682b31e2e0a143d1835d05fe0c3c63047a3803a3c6c01086a9014a06ac0d3843318be316462a8c6718d609a4307851914c11c6e38d8c5c8ed71abc355809701763b9a38dcc9319be31e46768ce901660a5c02e80d5000311ac28c8000811f1abc35687a30ed6)) (q (ReplayFast.packedGroup 6 0x1ea63df87a90ca93f66391877f0e0a04527e4c6a91f920d0c58a4fd78d522b4a7eac62515953f4e0528fd1814618ea7cdc0a3013a07ac0f88f9a9f9f33cc13a8cc49e1f1aa4330866b00be01847878ce89f9b0a6c1488cf89f97173c31e4ef588d63bd2789cf1304653f263548a809f8f328475b8c9e9f8b1bdc7e1c79d0e913f0604b80a305b1043e62380cf021d3efe23180929f7b3e5c56c46f98df20964397c77f0e5d3cbe0338f2e84eb07dc13a47658e9a1d9213bc06304ee09827ddc2ab0c753d667ac80929f731bcc0494e938126124474986f09177019c45d427580ce09d41314ee783ea3b9a7dbc0d502193ece0638fb29f6b0aa41ac4fb3884619b43308f2b1e2e0c7a7d8c05f04b13e9e1b580928e7b1efc39e415b80ca1abc35482a705a6025c05e815b1f3f3b6406c81809f330b041b34f8b8d5e1ab4146828b186b0a94132486986ce1d4c34e87550f7104fe04b82d881df04fc4348c7b01de30d4019804d013203147c58c870c86323209fc0ef186a04fc63e486981de30d401980c3027a0132377c0c705b10516397877f0ddd03be0778c7d028a21a278bc2a705b121a635780eb02f6247c0b68c7289ff1ec43a840ef90d231f419980eb0cb219ac78b80ef099a13fc7b5c03700a53c5e357817f1ea23dfa73dc0c31dd921a663e80eb00b226dc35786ab114a03b44348c75042639ec63d8247049a31dc64582ff07063bee0608eed882e015273dc6af06ea030c0bd804d1dca25d2434cc7d01d63dac43448bb83fa0ab413248698d5e1aac4348ea11d760e0a434c0eb0d5e19643358043007613340bf80ef81de22ec07988689a271ee479b4c33854e08f242ec7410e531e9439447c1802600c4366c18102b90dae3ce86f6825b1abc355813902760e0206bc0970da1016602c8f9715b20cf43548b2f16220dac3668c5510ba035c0948121033606a464486bf0a7e32343e08b1a82531abc355812d02520e0242ec36b0d9a31547d386cd186a1aa45888b2f00b23e5c56c833d0a7a1afc29f8c8d16361f040ee88a509ce076c077cb0501de247a3e0c6af0d560e0c2b6876b85563e42366c42306d62cbc02c86cd01b23b6405180a5034a31ac35f863b18e11b361b586cd09d613b41978f9e8d9b108c1b58c33160a3e7c078814711490dae3548b1106d613b42958b048d8b0a9c775436b951201641788f9715b20cf41b586c518fa30d463b832f0d9a0dd47cc82b51f151b3635786ab070613d406180548d8b208c35486af0d561b1406c815d1db205c404b8381065e13d402a46c586d61abc3558c3d188a0cbc3628383054e08f400a84f51d311b1641186a916222cbc0cc815f02b600740ed823d1636029c29f855118990dae45286af0cb21aac33580eb01e22c1426684eb09d20cbc1c0837f018e3b8a02cc9b700b23ea463f8d090ed6311c1b588a506520494366837519350dae35488231a121dac62387c102be00745448b11165e1b1458d853f1a46154427c80a7065608f41b546c58a12141c1958b2d15ce17ec36247c18d522c4459781a50332348c64d853f024a2c6c27988a48ed71aa45888b2f01b23b640d28d230a7e2c6c09f84f1065d1b363b58cf886d7342459786590cd219843568ccd04562c9c3b58cf906ea326c09288a5064e1b1459685db0bf617cc73d8ae71a262c8202cc823136e0d543e0836b03460d7415982a900b23bec6658cf7048e32ca02cca8906aa26dc41187c106d6068c1ae82a9056e0acc334866100b208ac59385d50bb61b34362c6a916222cbc19386c516590dae3578c7d186a0dac0bd891f01da03cc45284ed16091f0635786ad1e0e31f43e08c7b1dda31d4107824710ba31dc14282b31e2d3bb6776803f1e311f061b483548d8b3cdc3d687c30f821b1429f84f316353ebe27984ef00a93cde33e86989df73bec63e819d1e563c6c0b9801d00263cdc10d4efb9df6068c63e4fad80ca1aa40af815b0d5e007400980d91f5a086a3b5c0650d5e1aa435582bb070606640af876b02b53eb613d818080b3016466446cd9e363bb43664f6b986a0dac639812518aa00d47b547b18f661ec27d5c6f901253ea663f842318c53e9e26b8c889f4b3cac79b4fa385d21d0c3aa87b90d353e8601b8f7e9f3f31842118c7c8eef1efc3bb4f9d824a0ba27cdc26519c53e5e7cb8b2e9f33323463d86a9165e1afc6448e8f0df93e5e1a18a889e533ca42d386349f2b347c2328d269f2703640af44238342108a0bac0650d5203640ba815c82ef02ec0bb4f9188e618ea7c7c7c30f821b127c6cc790c1e3212774c09701823ba27c3c0c1025e0132647c47f0c75221e23980a890bb0aec4438059056e323c7c3885d1f1700cc7c54f1d856e3e241ae485d856e3e3478e86610cd6217417f835d048606ac2e784e490bb1abc0bd8c5b192231dc61e812502c621727c6c1a706020d727c3c2bb00b20adc78d80131f153e1605c8f569e7b0adc31d4f0781b23c6a647c8870576016415b8f891f0d30ee0fa821a986f30dc61d8c0f02c6304a61dc16b02ca30d261bcc3718e6059c60a4887828e3c1c7c282b71e3a089415d86af0cb219ac7c58013006200cc01a8037191e3c6c7c0817d099a02cc4438c3b04ae091c79e4c3b9876049462c4f3d844a3cf4469898b01de30fa7c5c04d013618ea7c3c35d06420d627c0c1a71f01) (ReplayFast.packedGroup 6 0x1da63b48ea49eab198433485d91eaa408e68f8ccd1a3a349c2d7860f164d3d5633086690bb2408c6698d2d1eaa3502811c4d7161f2c3c3078b2f0d7e408a587c6610cd2176406186ab1a6e352428c8b0f113a3e862b68fa11a8d3e367c680ee9fc7183c8204fe18a2a3f7a7d0c6a920d62c2c2ac8ca8961f1aa48358b0f19ba16b46a6489d882a181c7728050837706ec36ac0c70cda1984097889d06ea0c5c36a8120913b04bc0f38ea509de3d4a3b4cf511f0d1b560098f8683771dac82d81bb190e31cc05a86d51f7506ee7dd876b0252416c12b845708fe11f436a8be7091a06ec65280b520cd123669c80b5194106ee7a086ab0ada1aa428c876916161ef43ae8135113a06ec64f8ca3071e12341ea4be79a4202d464d47698ed21cac386851920ad04a682d82570d5233a466380471f4233cc2328129025e127c0498be7025e030c63c8ced0256100c02a449f99d233cc2328cc7008e1bd437b87ab0f3a1d7c3bd8fe1093e33b27f0cce919e611947f18c7897cf3a3c8438cea825733cc334866119ce176483b8fe0825333a47d08cf308ca331c02380c318f2416c12b86af0d5219a43308c9320be04a404980ad016a3074675806300622f9c20a83ff0baa3dc47f08ced0aa2125c043817b025601325f3c0310186015a094ccf308ca331c02386f50f561d7c094849f89c6339c1c7907707b904a637b879d0ef61bcc3de870d192633cc23280c3198e338c67686bf0a3215140948559029a2f9c005849ea0bf324c6748cf308ca331c023905b0cd2198482f8093016a33ac834847108de41dc67685d91fc1417e6798465198e011c06186f50f561d7c8328ced20be11c41c7907719d60f5c1f683ef19ca00dc02bc13500ad419637b879d0ef611947f1cfe319c53e86832812f1f7633a43b58ceb08b2331c023905b04ae11fc23e8fa10126421e0588c1d210b00c47bf4fa199d2339c1c78c7919da146422c82570de61ef43b48421086e10ec6728fa1183941963b58ceb0556030c63c8ce920b61aa43558c93016a1b5481580a90ada33b428c9064a0b7416c14d82991999416e82d8ce28dab11f47a0847f08ae1dac12b80930dea1bdc3d5879d0e3e1d2484286d5210d422e68790898a323452843c09b05560b6236ac6ab01361abc1c0908705de1b52843c35f069611f47a08ccd055607c48098234a10b1bdc3ce877b08ae33a463c8ceb19da324c841c519210315642a1507f88ae11847e58d1ca0f341e46384fe999fa337c3078d048ac315842a84fcd9f9a3fa466f4f2d871e3cb283ec05f14d941ee643846f190541d6330866907a61764676907720e941e63078c5ca0ef33cc2d78cc6a0eb33cc6638c5d0d7e0bc456550738d521ab4032806300d2304c22890631909416e14f8cc698d7064c0cb8c6b084632225f2cccd1a4e1aa433486610bb234742d78be497cf1aa4334866107a616bc2ec8be70d7e416a7e4cfc91fad41c61b08fd68e371c6c682506f88ae4022836cd2108de3472835c6a90d7e2c52834cceb08de339a833c47f08e6350a832c55910913f7e3548d3119da352475b8fdf1a75418e21d8838a0c30e3c7fd505f99da11ec673505d831e06446914f139e26024a780c2991e01416e6a18ced0196414282cc1651ff1415e7f9814f0a76108282ac75d20a71ef43b4505180ce0a94054442f80d210ba827c0bd0151413666382771835412e612827719c53d562d78f54a0931aa46908e8f1935411e187835ca08b02f481c50438d5210ce0348432a0833d543158b2ea07f1ab4035843b08a240f657b8afb0c622bd281dc60f151140e615380a8a04334e46a3860f204140de6798277186140861e986690cc2408466a4fcb856a3f2a814c18f00ba40a281ac09b014e0b5a819c47f205d40c6238847f1a8d40be15a863aa05b0a5414f8cc8a05711fc7dd502981aa409e1788a6ca04b16a4593502399ae352433486611a6240862ec901f8b5e2c9a13bc2a504ed40763d5875f1d3d406e177835c9a4f023c693501981360b62595cd410cd219842ec8f671655405e69c86ab0ada32842ac8b1ea02b024c37a87ab0ebe0f5c809c5a70c6d40466148289144309ac510500f88f218ea806c0670562099401086a908f210ca805c47320130ac431d4f6f9ede31c2800cc651edf03540a8449f8dee1e743bd86f30f7a1da46718ce71ede324c6768cf308421afc21a85450aa6156467583fb093d04a63548ce3192640046768cf30d7e15140db81b516a604a446146fb8df6024a803cc6b0a32319a779cd490a323bca369c7ab0da53bce3548ef2a00b1aa468e8d231d6e146468f50039ede146467645478d7e151a800cc9302c630fa7ffc09701460b5a7fecc6b189a30b406a816702953e367c68c8c9ff7183c2124ff98d521afc28c89689fef198433584e49feb183c7f74ff38536002c0068151083e097236fc6df07b53fc61348a329fdf14545884f4d9e9a34dc2308d409fdb348c0d48c629fd71bc40494a2186c228827f4cfcd052a338a7f3c25718f207c47844c238d52118c2338c229fcb3f9415082a319993f9666e829f1a4d3f8e35f85190a8d3f863548ce319d21afc28c8be69fbf183c5884f099e1208c27eecc710d5219a4330825d164e1cac2ec87bd1d6e1bcc633846501253f1e354846508d23f1a7e2cfc501253f6e0cf81ab1935))) (q (q (ReplayFast.packedGroup 6 0x244a1f0c6a915122a0420d8a7c8257017403680a51e823eec7a6812b1a3e33346938d1d1f360e3c2d783e118c60354369860f19c6412c13a8cb500521b3a369c661199a02947dd8d271a3a16bc33485d9164d0f8666680a51f76349c68e85af0cc219a42ec86af0d52042c0cd8fed193614645f2860f19c6412c13b816502fa258a095c66100da02947dd86690bb219b40958cd31a823d9c40180a51f7635040d48d3b0d7e2caa095c3e100da02947dd8fe50cc219a42ec8f4d1e8201740c1809701460274336812b063e1f7c0cf8aa10daa095413a827704c2099413381eb156a22746688c5b19224134655838f01aa059401480ad001e1b4c038489d85e2319462b8c59182222742d780ad18de2b261248f08956b2a1c55a8cd10b52227466d4ab5950e22747b846d58cc219a42ec86d5113a415c6688cc719b6183c8124aa18cc219a42ec8cdd18e234dc44e82f11a9a16b454347df9fee04ae330806d014a3eec051809d0d5e19b4355819b03522c3c095826503760c5c1c090891f910f86330806d014a3eec33485d90cda0f846698d411ece1f7c401c31f18ce0bc47ea8ac88fbf34e4355819b035232842b68d3b0ab21afc5fb43e180da02947dd8fe50cc219a42ec81830d5219b41f0831f0fbe067c401806b04ee2a8436a90571fea413236ad03b0da92a867a6805d19ba31c46a38ca905e2035405a8a6c9007198433485d90d5a11444018aa119aa40fc60d4aa18d5a11447e78c271541200e66e8c711a8e30c4178843b14f91f7e7fb83e180da02947dd8fe51e9a3d0402e80a3013a1abc33686610d56066c0d48b0f025609d413281bb062e0e047e485191982350c652827707c230b2095c12b19d90f8621d80b100523d6a036c6ad00da019c13b82a504ca00547ec83e118fe321463b8c8d1826030c05487df07a613544018fa1156a41ec6448451191610ec35f85ab17611f7e0368067054a0f8406180a91fb2323463b8c8518fe09dc33686690cc21ab42ec8c830b5e1f7c18f8c5505e22a8456584510d7e11c464443e19fb201b403382a504ca0f8469380c301523d641e98fa120da18fc6924f5980da09541f0904b04ea32d40148ccd008e3f647ca8d271a3e017403382a504ca07ac68e838f0b5e1f7c63180d50d9f003c36787bd0eba326254dc6ad08a23d6454d8f6905e2335431f8cda9ed32a843118f68953733741788a9a9f43030c00a8eef880a014255ac0c31ddd2a6e3548d47206e3bcc21d8a9a9007032c23780a887c301b403382a504ca200c00a80c301520f8402841bb818606ea401cfd91fca01b403382a504ee19b43308f4d0fbe0c7c80f90051006334c6338d39185202c481448038d5a09dc228806704ea0a94130826704ca017433086690bb23d347a081eb04aa3e8455a8fcf209a3354655843b016200a46658f5b100632427e7c2f118d240fc6084ab584ee09545508c27209a3f3c66a4aa18d522a8455a4c278b5e34bc6138fcf88762a8c3188aa495432b2420d8aa09f4301746388d47206e3f3c69b80d51f41407e330866b0fbe1392802c0cb1fbb11c405447df80da019c152826501861f7a7ecc06d1fb211f423f809b00ce0a9413286610cd61f7c2724fd9854a18ea7d7c0b114d93e861c78029087602c403a800f0da71b4c3764f598d5a1144354900718d2304455dc43b15dd1f7e00e866d0cc206ec18b8135024106ee00a87de82533d6403a406d8cd2198403681291f1a063c0c6905d1a3e33346718d2718c6138c30785d9203e3472094c12918fe40ac6354129a0564172036c257025206ec7c68abb1f5e01b468f8d270186183c684880309aa20161e986a9200a3e841ff8051006600c47a88c3712c9200e061837503c305040f08f51009901b63368661063e416c0368cd318ce350402381f101aa0bc45468a890c623f6411a406d8cda198418f905b0d52030c0368515162241e430782f119b91c0e20f8fdf1f9241ac1ba8d18883f146480382f119ad01b63548803100a2a04544841d20f2183c20f80d519ba07c481481150e061c043ce87ab0dae1cb4387800f04b2052c012806d04ce05840428c309f5f2aec0dd86610cd217648118661037619a42ec866d02520c7c7d78cd318ce35047b382f1150d3ebe55d81bb1f1a19b43308129063e416c12b8ff71f5e11c47ee4faf81861aa47d78550a00723f41a1890e9fbb1aa47ee905f20062a0282fc6610cd2176482b8cdd0c1e3e5c665837515b1415e1788c6518e241e480f4fdd8d5214545888a810c1e33747a081f105e2319462b8c6918e241e42d780b51fb9400e04d86610cd217643568a89150e183c20d8cdd1a6e29f42d68451089a35340188e96957706ec7c6866d0cc204a418f8ce319d2331c62e8cf305e21b541e984d5100d204e0188050900f1aa467690030d7e2aea36ac6a90cd2198467385d920ee145455a41bb8cda1984094831f0d5a0aac3b5880701de31fc6428c7718aa321c06182f1037611f405480630daa41ca403c12903760f4c23e84d50ed60aac3368661063e1aa435680c30152018c22888071a3e401469090631849201e3548805102e208c409900708360bc466946d588a2106c40341bb8cc219ac81584e4825304a40dd8f8d09b61b527d0cd2319361aa4355856d1a4215645ed4f5582ca30c2752cd490d563e8236ac6d51ea9) (ReplayFast.packedGroup 6 0x317428c82f1156a285455d8c18900f0ffc02845419442335c28c8c26825701b4816818f00ba04ac6698ce9008e07c4403848300623a84687448399d233f435786a90d5a0a24614826b015e28a412c8a330e561ef437980930a8234ec7478d3908a2116c5128d2d090610fc51183f91a51201e67e86af0d521aac1c18ca106c2078c05c8031151a14fe3548ad315ba34ec29f880715a9078e6748cfd0d5e1ab4808412b80da1aa4095880f1d1e078c6388b0f98de1be6036902d031e017435786a90d5a0a24587826b015e28a43fe8a2f0a32107466b809303e21be2638c6a91d1e1abc3568d010a322ad455d8285195e28a41368c1f18df00c475341e38d523a3c816818f19be331c676804708c6146455a81e3187b00c475041e382821aa47478ced0192017460e80af01261bdc3ce877b187a078c2a98542987b3d44750480f825611cc036902d031e017435786a90d560e0c6378cc9192203141b080b3101e2b64569841b083a1464567809319ae1bc42a887bb0aa6125c38a81c5038e058c0b28123187a306c01c804e98df04ac23986a91ef62882634c18f00ba1aa466f8c1d19260594057836118cb0714499892b0e3210747d34c638dee024a510c0470d561abc0368383205a063c02e87df0062318c6138519194a0d840598ad9083a024c37b879d0e920d2c20f8a211a29309e01886ab0d5e0e0c3368661184d318e018866d0cc2340462cc519184f2ad47e4831f144304cc7bf47df8d5e1ab4144817d0fbe309c6268519194a28846164c4d8d522b4c514836104d63052613c6a9192a307c68081650a32245a3efc6a919be30746498ced02ca0d8428c892a825701b43ef812b184e00c47508cca984f33246638cd50d5e1ab41448451183610ec1358a2497cb2f9466b412b8fbe01b466486af0d521aac1c1812b192202e4018836115a614645468cd68fbf01b435487df164e158623f8560965711647b94b27808e40b40c78a9b164e07c45f28d4308b22caa5f2ca9b006214647508ab49657030402e8d01016e024c37987bd0e1a1cac12c82671eae05dc0b08c4d029703440a54b27806233b428c8ab5154305047bf4a9b8d5e1aa4356828908a22a6c5878aa119fe350c1358ef8961f1abc35682890d52307c61685191452306455a8abb806a3a8255ac6af0cda1984355831706fe3f22550c6a908762894577826b0a32340254dc6a9183a33b4675851915751f7e036902d0d5e1aa43558383025602e401887df151b11fc409c551100f13cc277804e8fbf02e4023818f00ba1b3c0f888050de61ef4386872b04b2099c7ab87df02c2053c0a580d5200d20164018cff1946350c0598fbe9007116404980b7016a32523efc0310172018c3568f5701123d4c369c40d08991b3e355856d0d52337c6498ced19d60ca61b081bb8a3215645a7412b8d561abc03683830cda1984356845102fa04ac26b831f0d9d04ae35786ad05121aa4355856d0da6146448b8aef16162b4c514806f036e3052036c06d013a028c0c1812b18fe321463b8061008e0a7c7e98f8d191a09d413b826104ca119463a8c1304ce005401481bb025202c40568c871d4e31ca0ddc43d087632047488c86825701b40c180a3013a19a4330805d025606ec66680471f36200c7f28d271f2a0ca4671904b04ea099465a80211f4217546928e8d0b56092469080b11e110ca60dd88031f2a349c7f2806d199a3e6c68f812b0306025c33686610c1e1f7c18f83291fb620141ff8813008e017461280ad01261bcc3de872b00a2096c01a826d1969201603681bb0256333468f88031a4e183c3ef866d0cc20c7c1948fdb033e3e547f28f9b008e01740c180a5012e027433486ad17ce024c37987bd0e56096c133880500620224777844d0baa0e441fc83ea900b348468f86af0d5a3094228817d087605944a54329835a34240a0837506511f7e04b819b035220120ddc66d0cc2200c0dd8cd30fbe0c7c63382f11a822a343128a888fbf200c0dd8d41025601b40cd81a91a761afc69d90170902343c0998f78837701b4051809d037609940108661100604ac05286691f421754381c40307d506ee0368703033e19b433081bb063e200c7f2812b012e1f7c1ff8813100d2a1e3078fbc900f19b4330831f0d5e05f44038a870c1e3e5c48f8ad9186e04b406b4a8799ba32a46188c7105e2059447e48078d52331c60e8c5d19260bc40b2851512091f7e0cf80970cd2198436780311dde17543ef8fe30cd219842ea86ad19ba31c46a682f1150e0f8422685e307f229ea381c66d0cc206ec18f880302560f4c03680a3013a19a40d6870304aa09dc1328021100e3e842ea8e8c900f0f4c33486611f42175454d4703900e1c0c55a480799e6331c62e82f1100d06ee401812b07a601b404b80a3013a066c0d481bb07fe3d4c5878015006209945504b0f812e0142550c6a915422c3c7ef906b122e3d546544b0f8a323bcc6528c2d0c1e059448f4ab58d522a24540860f1de52a866798c1d1926416467641bb80da06a40cd880302560f4c04b80a3013a1abc3558aa104ca06ec1c082d895433f8444ec51920d63a92401cfd300d91f7e0cf8ceb1926331c62e8459016a40a2367c6af0d5a11440be83e10fbe0bc466a8c910d9e306a3efcc5718d21b3c60846d58ab22c2a369cc2d194a350c367c1650876)) (q (ReplayFast.packedGroup 6 0x1bd43d5871f19c63f5c1498047058e3ca20a5cc9b030a017467c80b3008e0a4c691846301261bdc3ce877b0a324204690412b80da1aa409581b903763a3c0a58cfd1efa35020a5c12b00da1aa40dc81bb1d1e052c0bb81e114c206e424f817683c3127c67b417780da04ac0dc81bb0d523a3c12e814b0cda19840bb8317150e33820bbc19f018207820a5d02d031e01746828cdd1a8e011c22c80b701261bcc3de870d0e56052c24f8d18829703040c7805d19e607c412c826704d630c47ab817702c2052c629425d8d561abc1bf849f00ba063c81686ab0d5e0dfc12e86a91d1e0ae43d186a91d1e2aec0a0846506be063c02e9085008e190c6158cbf048e1be215cc2b9033e19a43308fe90182208c054904108f6176212ec35f0d523a3c0cf8d0519ba351c0608abb08b202dc6628541083e30c413382691eae33cc0ed85450aa106ee0dc812b00da06ec6a08d3b0d7e097424f8d0e84bb1f6455d8d0e837709740dc81bb0e46127c68a47238cda198428c8fc90ed20c7a0ddc06d037206ec3918cd719da2c3c593472380da04ac0dc825d0e46146483541bb9a0206ec28c849f15691c8e816818f0cda19846828cdd1a9203040238ef50a322ad47e4814115760bbc18f8cc5033607b412381e7045e154c391877f0efa150a12ec1b9025601b4816818f00ba1abc355835f06fe09746698cfd1a762aec0238ef51976091c37c8c3d18511f6665d8cfd0d5e1ab467482851fe10976355806d0d5e0dfc0dc849f04b91c6e00a804c8df309bc05787348a833314057826f083d127e03380c102822aec026801500623e2c131425d8d5601b4357837f037206ec12e8cc7161e2f9212ec06d025606e40dd825d08ca30f4023806d037206ec095902d031e017440786f9183a02bc24f809284bb1abc35486ad19e6352455d8519050a33141348a288377332466f8c71164d06e6095806d0d5e19b433086ab070609740dc8cd319fa350465083610a8234ec0d4831f18ce2b641788625152106e612e86ab0d5e01b41c1866d0cc206e40d4831f0375107e66e8cc5008e091c39a41bb8a2a3f220dcc6ab0d5e01b41c1812b083e06ec6648c950e363414680804703710dae3548ad315b214643078d4884bb01b4095825d06d515066a086bf15b90dae67e8ca106c2350435586af07062b643128adc84bb1aac357806d070604ac354825d06d606ec2a087d9195200c405c881308e2333a3ecd02d0d521f6401880b91026337423887a28fb302cc1b0818f00ba1aa43ec8465006202e4409804700ce029c238826104ce09e43218735048e32fa3ecc361031e017435480310172204c2a2c04700ce029c818826104ce09e477e82471989150629e902d031e017435786a902fa0ca405385510aa615046488ca91f8e305402380af012640a437a8c570f56138c3af8e9f193d15060c7805d06c202cc2a28c1b02ca1f642a04545831e0174023854102ca30c423290290126304437a901d1ec915063548c6483771aac357806d070604ac35485410a8a0d840dd8cdd1eea335c28c88310371151601886ab0d5e0e0c336866118b232920ddc0b900621aac35783830a8a063c02e80b3008e40b423280930dea1eac3af86ab0d5e0e0c0dc8833100e119402381ba906711940238e9f1a6115166a4851920e1150635586af070605f41948099142a0d842a28541008e20cc35f8cd6942b1abc0be8ca9194a14647fc8ab5186e200e0198f188a8b1aa41b0854108ca06e461681650a2a24aa2a0c6a91a9230c428c8165125506ee35586af070615b40dd8ccf195106ee1b081bb0372190c6a141bb8d52351c0dd8d4886d71aac3578383205a063c02e86a91992325438d8d05008e06e4680836b006202e4409804708e211ec67f8cfb10060e3c2d786f50f561d7c02883ed07ad0dae023818f00ba307c05680930dea1eac3af902918be138c77f432980ce1abc3568f3104c106e6816818f00ba1aa433686610a321afc55a8fc916a60c7c09988c3037a06e42a2809306d61dea12ec06d025640b40c7805d05720ca420f854100c602e4054847108f63d045108a1516561bcc3de870d0e560974004851502a1097605c803100c61ab412c825d04ce183c044844d1d2e19146a64a219e9233ca2a0c06d02561aac3578383065205f42a086ad051214546264a15a04234ba2a0d02d0d52331c6498c1d008e0d840b28c690a5224aa20fc06d0d561abc1c185410fbd0ca63548fe91fdd04ae03686af0d5a04ac03382b104c2099400a81f7051a0ca450a841f1542343a50ac12b05623e2220fc6ad0d5e01b409580670562098413281f7051a0ca405d8015015211fc550908915690ca609582b100ce09940fb826104ce01b4816818f00ba0ca46698cfd19763284023824706c202cc8378734865301b409582b11f121ab435780670562098413281f7051a07ac00e832908fe02e405443298d561abc1c186a90daa02e4054847308fa15b47a0841f19aa32441948cd6883f01740c7902d100a1bd43d5871f0d561abc1c1866d0cc2285418f8fc90a32107c6608247045d285602e818f205a201437a87ab0e3e404c11a823105de091c090813319651b5635486ab192a340405c8519015211cc2b686d519fd04ae7e9812a901f01b440786f918e22a6a407c6af0d5a0a243368661063e1aa466f8cc719da) (ReplayFast.packedGroup 6 0x1c04086825785e2331c3078cdc815f1dac155806d084619b4330831f0186019435786a90d5a02bc13b826508a2005400e804d02ba060409d8d0f03c731840f083e0815f0aac03680c30d5e1aac35680af02960e04169828b00623dfc27b805083c30bc4665414b828e052a0bbc2131d05052e06180650d5e1aa40268f0b002600cc36640af815e01b2077c045008e316a057cfad014a3eea036c06d117603bc6428f8d0256320c0248461071e052c0bb8c7b18fe31f406088bb18f20a6c12b81411576013463a8013004a00c401b82690906304c6408c55015e10f40c9812882ef22ec12b8c7f18e606240958c83009231e414d8c7b0166024c37a87ab0ebe0d8435586af07060ad40bb81f51e0a08fa0bbcc7b056a22ec63c86af0d5a31d41428269130a18dc12685bf1915052e0778c8500da22ec7c6812b19060e3c23082b518fe31e414d825701861dac0a58c8719160fcc0bb8c7303c200c4026814118f905de0248189016a4052077c1e31a12078c03680ef02ee33e406088bb19c6347c35786ad02822aec0268cb5050a00cc0188f51006e09a46238c250a7e346a0bbc0c111761abc356817704ba0a2c018841b809a050468441e38ac203bc036866d0cc2078c20e876906321afc20d8d188d7f0ad4336866106323f24647908a883b03040a08055009a3d440f285050665078e07780c10ac201b445d81e31f9a063c12b86af0d561ab41af837f02822aec02a804d050a0054009803300623d4420e84830daa0bbc1a5874b0e921dfc3ce87130eda1cb435f8cfd189230a460c816711d51afe0c786a90d7e3fcc747836b0a2a3fec7b746d58cd2198419782410c021b3e20185d28d7f063c7fe851920d63dba241c19b060a048220ec06d01de030435581e30d5e0dfc0a0804d1dca00c4019801500aa0fb435688bb15760a141af85611f9a063c12b82b5025608fc11e841d0b4e0bbc1828c8f06961d1c3a587490f561dfc3ce875f0e261cb47fe86bf197607bc24146bf831e3fcc231851907ae40022b0c0ef00da22ec0f18ce1018233a466f86af0d5a050455d804d050a00cc0188f51006e30fc60e8c1919ca14fe2298167087a23ba20dca871a1d078e03680ef11761abc0bb86ad04ba0a2c01880c703c509760638259854e0b5a0bbcabb02ed078e026814301dd078606382a711761abc35681e106ea2aec14582d283c3031c15388bb0d5e1ab412e81778cda198401a86c51f0e0c620a5c2a70b7e18da077c06d1176095c35786ad01de052c68f8cf919c60784693860f02ee03140f18051006600d40188f51050a306461b88f883c7349c67c841504b105de0a58d1f00da22ec12b80ef02ee078615a8f9120fe326c0c28cf9016622ec7e6812b1a3a012404986f70f3a1dec690902f08fe420c691414b8d561abc077838300da22ec0a58cfd1942078c1b0803101722b7456c853f206618946a0414b8296106c06281e08a8b07d4110421f83ea087a1b5c45908ca351a0a5c06d01de1aac35783831176052c20d836b093e1aa404b809b0aa213cc2778052893f014427b804c86d71b3c44e8d01194a0d841b5414b80da0ad47c8814a88371aa4356803300623d4401b8c3708a6245c48f841b1225052e036812b056a03bc35586af0706063c45d8fcd04ae40bc050809b014a11fc3ef86cf02961b5401888050de61bd43de87ab0e1a1cac3af8ff30c6e04ac0a585a70b7e127c1f68050893f127c1eb8d2f0c8a34d22a0cf1519510786209805081df01b406182a711761abc35586ad05b20b5c1c080ef03c20a2a24fc46108b234ba20ec0490fca20743fe821119710ae604986f70f3a1dec2a1425d85160b5a0f0c1471e15052e355856d009234c46978c9f0ab22062095c47d1f9503be01a8ebb06421b12036c0ef025601b463b8c7d18f61abc3568abb093e31d463c8285048e09a44c140ef825631dc0238c8500c201b463f902d18f603bc35786ab070631cc0c483610166052c0f08f8d191a019c23282b904ba1cd4133862304c607ac78442b9991a1bf463d41e198fe31dc07781e1083a41c20f0c0b30312011c03080930dea1eac3af81e1190e097415c441f80ce3a120f0c47f0c8a18d464585a70b7a3264641414b80da04ac63f86ab0d5e0e0c63b902d18f631cc0598c8500c206240238c891846024c37887bb0e2a0d840a5825d05723e34646806703c2190464542b9808e11cc31d86350562169c7f3425d818a091c1258c750ffe322a0a5cc8918e602cc64280ef0d521aac3568c870ada15645a781c70836048c59e908508a104ae036812b1a3e33e40a581af0572349c12e864320910ae6354825d033e158212ecccd1a4614646848cf9157632d4123849f19f232d435786a90d5a338c14282691319052e095806d1a3e017464d818502963e5412e8d0919f2326c0598ccd008e0a4c04986f30f7a1cac6938177018a105415c805119c600440f042b985261abc0f8860f04b6099c134826b196a309401a8f571efe04ec0bd425d9a4e33e412cc6411a49078606286af0d5a10543ff8051002a00c4146826282ef349c67c86431a41052e6848ccd02ee052a0ddc2b10c7906e601a805082ef11fc35586af07063f44354866d0cc2154427984f109ae0c7c198414b9936061435586af0706017469184630a32052c805847319f202cc02382930126)))) (q (q (q (ReplayFast.packedGroup 6 0x37c0ac477d8c3a114a3bdc09b013218ea3bcc0c30eeb00dc74b476f896a152428f417181b206640b8815880eb02c4015843f00e91db601a86d88ed70b5c05384a08ed3104c02a4767812e0b5a2e5c08302f917162e285cb0ce91d7e1cb83ca86e70dec1b986bc8eb311c420984a48eab100c027475381960b622b1c56303cd1d3e1b886bc8e9b030c401474b834e0aa41b4830106a51d2615582d68e8f0aa40d590048e2f06ac3a3434d834e0d32188c6eb0e2d0c2e188830b0ce91d1e15b8ea2805309b40144743887e01ca39bc40d00a50a061738ed10e9e0d8a13fc28104fe1af21b6c36d06651cce01083cc8e631c943b283d883871bc40e1472d806a0132395c5ad050f0e241eb4283850e1aec14147278ee212422a8c5611e2215420f7c0bf089602220a2c391079d00a601481ef00e2051412d4397872e0e5433a46d18e8a1cea09cc0c102721b42390c7211d5e0452352c6a50c110c76349831e862b0c54333831c8e47035408a471f8e5a3f0c1a5412980b604a238cc0471e111c5629e8f0e8e1b01847fd470b80c241822a3c46b0a8d1c0614f90288dfb118c64c410d830e0432117c047045d01d602d807484b7017c12d414d80ba05320a8c05d02a10f6602483d887af01241eb407180b601c21eac04907a90f7602483dc87b701241ed414f80ba053a11ac047046908c602382308467011c1194115808a0452088c0450221044e022811288430184210407380b601ca212c06108491be63d987928def1ecc39346f58f661e2a379c7bf0e611bc63dd8fea8db71d543a946d78eaa1d0a36ac7850f051b4e3d2879a8d9f1e943ca46cd8f4a1d9a35fc7a50f1916863e185a08d4f1f0c3c846598e9a1e02255c79d095519563ce877a8b4b1e7438c45a38f7a1d622d0c7a70ca912ae3ba84aa801f1b6c007459f8dae003a2cec18f05360d2a2b0c0471e01154606a80451e71097e033825e8a830314745453f81923a72045c0630115022603180888a4f19e42cf442d80d210b2218c06908610996033826484c3019c130426380ce098a290c6a90a41148e35485228a4b1aa4292451f8d52147a043c063010d02160318084899b19e42ce448d8cf21692241c6790b41111633c85a2883b19ec266441b8cee1a9a0acc06502b10576032815c87c31aa4293438580ce30d21bec0351d310dae06287fe869b0adc44342d38c321af212ec7a50e6504be0cd812f0241095e30e828484930a5405983610599078e39b872a83c31b2419a8e7e82e7063c02382f11f6d057e7e2834c82b7154425a852482971dfc3a5413f870a1ad41be412d8e9a1dba087c0351d75035e1b4813f06b1024e37487bb0e1501b606b8d0f00da035c684406d80da108c06b80930332052433686610632016408788bb0d5201940af801d047a0ad4096410f80da19b4330842301ae0c6404986a900ca06640af801302e61ab408783e11d4e1142049c0d71a1201b404980d702960924336866108460c6435780650d521ab40f188bb02b63b640ae80a3012e08f402681f5050a022409e818082b709243348661003a08f41208099056a014420b86ce829701b412486ad02b6025c0a5415b80da092403286af0d521ab4793815f01b2060405c814b80a2104c36940d780da019435480d70332057c0098ea081af01b406b814704921abc0268f7f012e0b4a06bc0d90276035c76c410d819e04940864093812601b421180650d5219b4330814b0332057c00e8c3306320dd47d9414b81260a9c45d806d08461abc33686610d561ab40a583810632056c3628175851602f416c414b812601b40a58c33002a007476c80971de1052e04982a7018601b4124804d01df0c8416c40af80ca0694802409380da019435480930332057c00e8c350d5201b403280930332057c00980c7084619b4330831f20b6106c35480650332057c0668013003a031c0b9814900b2108c32c86690cc21ab40578051009a048c087814b01de3a3c748841507fe167422985d504ba088412b8f8b197635046148f6704da286a077c0ef0d5a114412b8ce91a82319c69c8c2900be064c086845f01623c7a0a5c6a900ca057c066814908461ab4155876b0152114422b847f18d60f846748c671a7230a402f8fae821f078463040af818e1de2049c06d015e347c12480c300ca1abc354804d012609dc1528265003a05740c0813b1a11024e12480c3009a018464d81491f52061c21180ef0cda198418f805920b6338c3078d270ed634845f3845901261bd43d587011a12048c0c3813b021d04b6670860f1a3102be03682490186019435786a9009a02bc13b82a504ca00740ae8181025a0b62057c06d084619b4330831f0186092402880af1fca052402c86af0d56052c1c0836b082605d21b5c0c308390926019836a82eb030c21186af0d5a0b6c145817500623dfc02881230a16092220ec0650d520b6420e80a31f250dae03286af0d521f0212ed07519cd095e83c825707c10926077806b0062120c1248cd31f0633a42468d41197634fc0f8805f088a16ac564424981de018483c836b032609243078c530a82033c12e42498326331c6498cf319d632b467882f1016a16ac1248f128907030c02886590cd219843568eef081e17642d18604883b1abc16c82db014609ec169c1811e4d0976077806120f20dac04986f50f56) (ReplayFast.packedGroup 6 0xaa45f2471585363ec2386c10b0e291196232870c8e1711843854547832e151a039c1431df5009e0138072829b069c0a6425981860962641c5dd104531e61a18ec8821b01140864c7781863bba40fc05d0d5201846428eb71906017c63c88bb18ee403464686690cc2207a752c6a902ba007c79280a50866068c0364ea3885e10b425783930839207e2d785d9103d3a8615d83829d3f03ac1764e9d8f621a6274cc1db0ad931561098c549d2f007400982209d2307d41204e8f8f261a6a745c6710bad3a163258aa195421a7261dc03518750f661c483d8849309a412441bb88f206ea655c1f1195536162958d849cff397c732860f1c9d361629c85371285351e2f68d469aeb17b42f185f517fd353634885770ba5274e2f085f713a5352606182d89703351c5c085f713a1351e2fc85f51411350e1d383a513992e0e2ee85ed0bd62e0a5bfcb810bc22dfa37ac6f50c9135060f6829f045d1e0e05c87829a7f12bc2904d3b834a042269cc57f004534de33e8ee10d8116f62de8cb484bf07f412f48d391a6083c10988f691a7234c10a88e28c6f1a3c2e946358c6a029c31b4d35854e08fa2c4c67f0ae2162434c4cbf8b5e32fa373c6e70d8103460f680d09a6313b41e54d2f8cba195c2724c159f621cbc60a4d2d82d601c605680709a533ac41ee4d2789e61292692c0cf1eed024e162836680e705ac0568072805b00b40494d23899a3486337841c9a3f143468ec4ad0839346e55086469a331a3c2724d158aee13323a7c7b50d3919662a186590e0d0dde1bb874e9a1f18ac2d84d098d323b4c1744d0583e21c62680c2991eb933fe5878f3686e30dc43a940d1848e034267ec64f05d133ee3d78ed10e1133e634b85a10f5933de3b08f471d5e3d2c0018f7699e715dc2934cf18c1618242bb844499d7146c73c471da0a61c72673ced105d933962c4869c8ffb12b43fe4ce38cfa1b02670c2f1053e0b6a66fc61d0106115266ec38f0841336e0c68f2299af1cf43d74cd589da0cca669c2150b1d2056346832310293346345841a85030b7c1404ccf858e0d9a390c7210469333631586c08f930d8c36d87c8913b0ce444e4ccb9da20ba2664c719198f00341ee4cc58aee175a660c015047903461498718812702c40c881670a321d0c04980d0997f0a841184cbb806202e40274737806e1cda65ccead07d532d623e83ea829b0acc82340d181a2059c0a64cb39dae08f2657c51902a11c8e0c68722995b12dc1cd867499570a6411a454d884e1532654c4ff0d39329619c817d0302036473c48b7916e21940788954916f03b407988b68b131ebc3c48588994312b464dc6930ce932663648eb4992b00cc0294c938ca20baa648c3a5191f15cc2c44c8b896a147c40784e499130e8c2f8858898fb15dc63e458d8c4a15cc2c68610990f188c2ba861099030ce430e8083051131fe1d783bf00451bd637a87a0903715dc40bc3e50bad1a2634488158d8e106a0bcc06300ca074c0bc47d7902e206c62b87d70a5e14e440a48178a6214a440ac815189a205a63ec5ff099931ee1378d8498eb121c32341dd83ba0e1a639c0f11f4531c619a8c6f8cf2186c35e4c6b8b1631a635f874098cf0b7c07682e898cb018c032817e98af0cdc031806518ad31863408c5f841e0b7c17386d70f72316262dc5730b1531662fb869898af076c0be4c558bde162a629c06300320044032810702fd31360348065095e1492624c2d9050516d62da8674988f0a2404f809505b130fe2bb8674987b004400d8220986f12942284c3580d2019425a852498630cdc0e9817c985b074c1c04c2b80c601940be4c2782d6058c6ba4c25813e025416b4c23855a07f411f4c1f807a022260dc9e913ae0e8c4e74c198d621aac102c203040a19d260ac05f05223eaa609c1f5047d1096230838f07ba41542124c1188ca0e3c2d783dc97cf16bc1ed4be5818e06740544b53818e067c0544b2b86de0d4a593c0c10e592c3e7c787ac95bb17ac2c78ac99d021a6255dc43b086e358255ac64915431b8c3da4a9b807e041a548c2b30479035606780d51aa12a360728e78950f01147904a618b320882511c043004528860608143009d0b362be86910ce9078e14882cd03c63ec2045c4450c32186c0454a1b88d216a41eb4a15814e026c11f801500a1203e23a880e85b7061c78f811284fb09f405e808885ab0b6c04c82d48ea33b0c3a8489d81060602419c2a906b9208e2b8858a90331b1c35e410981b20562082c10900260412409c6250d85203e1cc83ea8b1b162437a879887a319442c643c98792005c1e848078dc6192a402c03d088e0e4c1e54803895e10723ffc4af0ffb0f0420e47e582361f7e34984e48fb31a4c18c42f585be0d0c17a47c3878211123e0c5490a411efe349811b0631185631286148f7b15ec01147bb855e0d623d9c7af0d351eae33c82d28f4f040420e47a58af615e401147a3895e147a3cec4b50a411e6e030805f0c2913fe27f836484e30b14138479580c2017c3b147938f621e623b1c5730c2d0c4602387631e8e1b747a5800504610706009821a80e3070418880708f2310bc219839308a91e36375875c8dfb011437e8eb102291e2e0138045015a1e2c08683df87be1ba23c5c16b00e11e1633c82208f0700c4043412f81be04ba2a6c54d0f0312d428f477f8342)) (q (ReplayFast.packedGroup 6 0x3b1676286c2a0cb12f429047c182aa12f43e0506389de18227cac4f7065d2e765ce8f9496ef2ddc5b84c6b842a31aa830c68f0ba932262b98c88a0bf095420c8616a0bb15cc3084ea19dca3efc19e8ea0a0b714ac29b8b9886b70aa41ad473d842a1cf282cc2151e1f3c3c328874ea0af1a442ea504786860d8a784c7891e112dde2958b7684230844823449b8936125405450558aea184a69cc68f0cea15f469c43b187621072587c67d161d1d3e3a7858a8e6b0a5405b8734a09b14c44f2504b8c4a184a5f8cbf10a622f320f1c0b703c5412633886368e9f1afc3a74c15852230523d9c6810f653a0634b8e8118b52f662958bd88f930d0c31287c8a08f17bc16386f58dea316a7c6cf8d17913e2603f818097ef18945fb4f2385be3c8a20dc2151f110c96192841aa0830b1c2f7864898f331e4762cec51ef140fe2b98612a06f084c81b503b8a6214a45db50379ef231a462d4f2781820602343c5750d0e188c11585b28927124c793503181820152816c17b02fa00e40834e779cee1a6a815c5f7058e3a12814c5f7133528d61638a34a04b0b0c3244ca185863282811c4b70ce93efe3128fe89e333c647df502188320e7c226501fa00200f40bf501d8c4a1b0a80bc5290a622efa80ac2c50c91404e1df8482a0232f2429b8ba697ef188c5fb4ba58d660e1a5c7cb8f17491b0631286850d812e3e2988b8ea01b12d433a4b8f8a662e3a5d2cbc70a6e2e92805c4770859205e3478816a00f18dc15a823ca00b15dc241500182f605fc05d8088863b046c18e4ffd8c4a191a7c7c01500420f2a5c3cf8f170e14cc2948b84987f19e461f4b6f96c614cc5b74ea78c3201fc7534ff78c32005c03f83c51ea92f765ee8ff69ff70b0c7f442f385be1a041794bdd8a6214ac5ee4ff79fee2f1a7fcc2c106c530de0318069012a028461b4ff78a522ef2403c697100e1ed27fac67d0d0219fc5654ec781fa3b1c60f817e898b131422a4ff38912191a7f8c19d02f53f863128d369857025404e81e718553d567aa845294bf3f8452f4fef8cfa3e8a671c62519c53fb631285f51a6d3f9625486531fc93fae10782e6997315ec2bb8cb88a2318943d787ad0f2e39cc30a851119c53fa655a8f369f2718ac2f086469e33179c79b87ad1ce614447c94d1b8c323c625dacd1b1e6d2e1e5da852d170d3f9e07587fc9fcb3b3c20e4fe39d56086a7f0c52d14993f7e1078f7897b72f6c298852917752f6e5ed8bc49fb708542f5873d8cfa1cf24b7c96f0a6a14cc4a54fd9872610c2741c67d0d022b3239ecf371d061ebc328873c9faf0e7c68e4fd59dfe1a727e8c5350a5225924b7cba30a7625ba7e7c2150426263a7e6c0ed03663a727e5c6910afe19d27e4c215042626527e3cfc717ba14bc4b84fc78a5214d44b34fc38cde19947e14fc585be3e8a5a7cfc5167a14b45a74fc58a5214cc59d4fc3847217627dfc5e71a2b34547ba4fbd841e27f2635cc6b05d93eee16f8f0e9f673ecc7dbc94d0a6625c27d9c53b0a6a2e92764c3431ce213fc3d685571ce63b227d4cfa90a6614d44a34faf9f5e2cf429d892c9f5f14cc29a89269f5b14ec4704fa9973e14ec4b54fa79f4e2e9c29d89729f4f14cc29a894e9f432fcc2998bac9f3712bc021803f08393e5e5dc852d17153e565df852d17211b86370869885030d0c1404ac99592323a7bfc2bb1efd261610a821313092f6e295853117b52e76295853717393e4e31886830d811ece16f87a90f653e3e29585370a622e4a7c6c52b0a622f7a7c5c6570cb6174a7c4c213132d30ce00a8c329f0f14c448346a78d4e1eb27c1c2df0d0e16823dec48d0a4e0f143de47c98f921b0a61fc693187d1316035827287a30bb417384c507a1335e66b8e709eff06bc1b34f7d8be232427bdc2151ef30b7c1734f758aea18c430849539eea3de44a0853312a53de629a853b170d3dd629b85310a7225127b9c03b010d3dc659c853b12513a761a18e9c9edf0e6c2c04f69873211d42164cd785be335a7b3c5771ecb1a3c33a4f5d88da12927adc1b7036623127acc69d0f5e3b4417482df15113d5e77f869a9eab10cc2368454995f32bc4974f53803e10ca7a8c3c30f4d3d3619a881889ff0d0c27f4f4999e212327a0c01d003e099405384329d6b028c0528eb49e73007c00b81069e63122c2fc86469e530b7c1754f27893202a2791c0f105d11b0e34283430d853c8634785d899f315d433f8cf89e3f0e6c1c984cc9d6b099401084329d1f19fc7478c868f8f17846668eb50f8d3c661db8c7c9e2b18ac2f083569e2703242524f0f99ae1a7274ec73f0e11345633e8e9d0f311ec63d8869c8bfb17f468a4f0b8f2e3c263cf8646999b1a0c6664f058ae63152193c62b17a1073e0e7832707013c0607980f110d93bfe67387ae9dfb12e433a4efb897204743ef4ef9897203a20bbc5f302ed3bd600b82209de703c44524ef185a20a3240cc67710312f4e3118bd2961f2c3c34d4eef8c4a17ac69b4ee58c4a0d5a770c04308a93b4e36b82e899f733ec73844ff89fe39c2761c3c51d7708642224eb58f623cda753c3c508a90b6e02282da9a1f0a9416c4caf836a22ba3c9c7930c293286245864a87fb0ff42ec86048bbf15dc64545898bbe1622646c6831a1d1bf60ca86fc990b06446574be78cf632823a1c46917cd02c6058874297cb) (ReplayFast.packedGroup 6 0x6d446c513b938606cc47041b790f621d40db885aa273051c3b450c381ca05627b2c0c5218521464c289c4864b1a341924849818620fe0a380549053030c77147f58a7214ec5c547f3895a3d923f7c619078242ea3f4c7ef105217ac2fb85f50fea1fa430c88508fdf30d441487ef0bee1fca3f7c8290a5a17dc3f74839909220fc2948838909314b4299884882b71aa4050809d00d201940ad513780c6019c35986b505153a2630e8e88a26b19e4899c61b193144c67a386d4986f186461b8851876e42ea414c85110513a2e3338e8a9dff35542c38d6090a3025400880510a160132425c8510a52212a3dec6190f7917ce2f982131dfe3cda7fdc6251ff544be010801f05c944b630c84cc9a430f0469087c29da7323c564878f0c9e3b4a895c28b20a20a32894d129123214c448a51298a6a14e457f5127803e12ec870c52521c2147a892cb450a6a24a2891c95b0a6225c287cc5f321f1245e48b852f0a56245248bc917224314e457e511da23a447e5858535122d447629785291231163622a8451073e10642c6511b83a603f444e51198c3a0b3c863849b084e114288bc6a916214456299853b12313aee30d83c71d75021e14580bd010d444e2bd82170f8544461d38c8e8223033c0884fcf8cf219dc3058d169f7b3f3c7de8a66a21f1944173510d87060caa3adc16b11a51d5e3ad8756828b00dc0a2510b8cf219ec0a2510981e2256a883c691063d44168308f2107ca182a127c85d049d1b4e15d86d2a20719ec74451018bb2133c65983090ce932ce1598cb2a1ff41ac01150fd8a4a34ec28f50fb8cea176476b90fa8e67005439950fb85660c2411e50f984263c3a87bc61b0a4d42de243864a8d4742dc011436d8d460db287ac2c7131543ce33d80b98d521af2018c0310171294621e826d14a143c6847839300d931663408c58a1df11fc79e4bff8c321232548c1f5061e2a42507c2b104c9281e00b80508bbb281c5ff8a090bba283a503c5f70bd6178450350ed8426083c50c4bff8bde17945ff4307848608fc1838ed6a1d714b447950e9866e05f2873c1fd0b7e08fa872c097014a1282871c15921bf004c86f50e1834a0562111c04300460ed411150df803e0f3286ec1251ab91da60628768a1b700d4110821b0c36133286cc96d10ce06f449850d583fa0ab411e4eeb9dd600d404c804c9e2f030c78b50d18066041a5adc31107ae0036003800d0e311106220827290db21b45ad88b1036a24d2436c86d12e606cc464486d837a06dc4364ed58726402a67cc045008e0bda2bec57d21063b52111c043044515f62be83e70bad0e6e33785210a4a0e6c8054c878c4a3c2462d479b90260cf4868473588ba065c39a471f86a204fa2d8c32103a604fa210c6250cfa15d479b83571a6e3fa47fd87af0f6a065c16382bd05921e5c36786e30f36321c30985b10b663e4c2318049071e08ac37d81f3025a33e428b8439084107ce0f9871f1f611b4e2b986bf0da643542c54f0b9e161842342c04321290bd634282f49cb716bc2d58e5a833306640ac4fdd818a06ac7ee46d588c20e3c1ea43df832a0452013c02707be04322aec3bb0c3631f20dfc7b90db61edc36a81bf0aba02dc1b350d781e61c2286ad03f0412095414250d384261d3a868c2bb06fd433e30d8d2108893fee2fb8ffaa19b0ac4865c20504c9073e36381ce8efb020c3be4e998d923a62761c61d1d851f0e30c87c2a15f186c8574ce1808e338277bc0451ded33de0228cf6a193017466d50c785a20b3c05450c59d7a41c2861c033009d430602083caa17f03b47d150bd851a0a2c16782649de301dc77850bb80c601a422950b980ca01a429250b7a106422283bc6650cce03a205cc0b901112d0e2bc83b509992cee83b8b3b0a6e2d0a85ac48d0a4e15e41e54f2b9e5601b2859c6710cc60c622e6c5cd0ce942c619b81db03012dbe5b785310a6e2d9a632c6910bad12ce25784b31cf130ae63280fd185542be2bd82170a4d42b60cc8e78953706040be80d9153542ae0aa80f502fd42a61718e78a14f30d43688022a0471a4c81150a58a921e7283bc52b0a5a2ce277ec3b509621072724ce49161614b45784e498a5214cc57743598d1e3bf20cec19d06b2079a71ac6b5030131ee7248c7b1c69404683b9010a14739e40be509580d2425284dc6a9213542864d68537135d427e51b8531147142762998b38863b0c5c18e8332a137420c64d506582aa41927cfc2a504c1326e25a8c9a8a471af47cf817c82b7056c29140b1805602c284cc1a101be048284bc1a31cf1070600e81c09e0f05f40c0806521220364783804100da42561c98022a1270abc1325091804200743548e791e360294847d04300d91cfe39f82e6a11b0acc11f46d1897a05543688eada0161492368c51f0a4210b40aa8eac85eb3de436882f4a117054c290507f8d22420c33a506fa0de2b6a80bd07f1331093e107824e9f1b405c7c643598132025c1ac50898d263bf2841c2e1210507be01e81eea10f0bf433a508385c6008a83fc343135141ee15a823e9cef19f473b46e78cfa1b9a83cc1550a4941de2988533172141d634984b905c619d276ac6931da941ce04184508fcb1f9428650718082041a837c343151541b60a98524823f047c3ef506b81b6037433a5069813602940f3439d896e0e72833c2df1505))) (q (q (ReplayFast.packedGroup 6 0x40246ac409d8122357c0d18d5100ba000c6b380731aa6116c05a810b1aae025c2d385ad0b5e35ac6b68459082e359406a8cdb045a08a40dd40918006359c0398d5308b602d40858d57012e0a7c00485ad1ad6105c41f8d5c8007000c6ad84131091000e0018d6b00e6354c0858d570306092c14980b3013a0fb41ff84091ac635842d6838916b61cc4048409d8216355c0018d6b0496025c0288017002606e40018d6b1dba3bfc02a80a5013a129487287bd13a214246a3400380e6354c0858d57181e30340b98d5b052602cc0014173882a029404b80a305ae1d4c25281e121c9000e20a8097000603560918054800710540858d5702e635a40f680d500ba000c6a881a10346353c6af849f05e2073a0b9c1730352353a0b9c1a51aa206ac6af810b1aae0bc40b981cf9e22073a0f6c4670466358a0e7cd5f0216355c1b58d5503da105404b80a31a8208d412385a71aba01546ad83710ea6073c30440d5882a042c6ab80470306318c75786d901aa353a36cc0972285168e099805481ab01cc6a9810b1aae127c06a81a319c2357a24fc1831eed118e89c8d5c846711ac2318d6d1aca0e642de40918122042c6ab85ad08ce08cc6b481a90356353c1788d5e848702cc0ffc0731aa5042e085914d0485042e04b810b1dda1b62085c2431ad6042c6b18a1b1e66168a085cd6b0486042c6b681ff093d168e36c8d6b04860bbc0398d53021635b46a78a1b01de356c05985a314c3452c6af4a1b821635b404b801500a2104c8a846d98486042c6b68d4f012e028c50d8d631a52169c11f80150db1286e05181ff0b8608fa085c10b0146286c11f823d14c216fc799cd6b1a9e01cc0778d531ab6437489c87209437025c00a91450099190629a88d6893f03bc3204243814608f404b8015093d042e04b80a30216353c121823d002a18de7fc804c8487286c085c10b012e028c11e80151e66028c11e8021002a090c04b80510c6e457c2e783ff1ad645446b646379fa6358c051823d002a025c02890d51ab2017c1008243030635b4234829d0c6e0fb40398d53082a359c05a800a821742042d38097021616fc2e18d6d1ac634a4776c1231dd934a623480970eea358417780731aa6028c8b48d67082a01546948d5f0b4602cc6ae8d5b06421d4a8b4c469071202d41f785a307ae357c3b081a303563abc06a83df1ad1042e11c810b1ad603bc6ad824d1aaa00d4110857721b63b743905081812e028c609823f0486355400a804d00a2105c6b5824d1aba356c1908f169d1b0b5c6ad4a61814608fc2df8097228a35ac0268737006a401477f887c8cab19543b0471b89b6358a2d1c183054611a467b82db00be10f60038d5907ba169c611411385de08f2077cd4f00e6354c8b480c3054e0bbc11f85a701de0134028812307da103420984031ac2359c6b1838908b60f5c3b08eaf022503be0398d5322d2030c1538d6b002e009401a80371dfe357489c80ef1ac235ac6b383f500e6354c06180550806358c22d83890e361d743b085a30caa0ea421a843d201610c46b4850f210115460fa8a60837711e403482b70152068c6a8855103763562694c2b3018a01cc6a981871dba01446b08015071208fc2d38d290225281e1ff8a071d19454631f8d668c8319046ad43d98e4a1d941ec47218c8a359a039c0731ad6050c3b491511acd00260c9804505e200147a58a6d1e1a002411a40058006001439046df8b4e0fb41f28d6300921b7a8b5c28f054e0aa46ab8d5f03e20bc411a8f110e4545a60c381891a9e0c3c6af51678b7e45966b5914f8136025c04c8095018a456c8a78d66a2c70acc6078c0d003a03948b1867521121a3c1225163803a0acc2e3914b048945861fd8d66a2bf10142e18a1507d545760088069012a1fa46b28d6b00a210546b3840508b2358a8adc0c3015145660b08158a2af017c14d8f4a94470e5c5114a1b9aba0c146a7471b87ae286c2d385ad1ada355c38d907aa26319146b544599d2a02d4024845900c2439c6ad8f6122623d2c0c4818b030a357c6b48d5100ca190c6b6877b0e2d439e20b8849909235727b0c28f05220a4c14b8d591aae439c6b64e9587de358401b83ed03fb451402941eb8c86356a097c1fd03ea0a0c6b3845b0092099c6b58e951aa602d48ab833505161acc09783691ab904be0fe8d5900be07ac6af8381025e0a6c7b08fb8a2af07f40fa8f17050507fe6068c0f040207fc26c4fdd88ce3f746b451558c86359a8a9c0131441454674a914f8c8a356a74acd5d229e0aac0608e94a29f18fc6b6412f8312064c0c78d531a9e3544182812ea29b0c146ae4cc199820142619cc3300a1452e17f8d5c87170e3c1c58d631ac20fe47714d0580be34128a4c36b0c8235aa8a3c24b048e35ac6aa864306d6359a8a2c1471ab93f76230845b1aca359c0348fdc99d7060c0c381851a9e354406f8ceaa28701547fcc1331ab916ee2d7838908d20f722dac5bb0b6932f62ff861b19e101de19c807703011d467fc87511fd5136626c84d10ce932de8378b30982f32f465b843f182d22fe78088be9baf420c3ec443da286375c21e8d66a28710fc21b8d648a8b19e42a25141802e0faa89fc0cf1ded3d867b08714a27b21e4079885aa27719dc1958d1680172a1c67b800b07a9219e43380f112ad06de50b8215157906d60db913b037a) (ReplayFast.packedGroup 6 0x2ce54386fb02461d94059805281a30074068400d8486011c6a7819503c2358c0a685af228e0032068c05f141e3562006c311001a0f7202bc0e11abe015c6ad80d103c2358c7ee80e11abe015c6ad80d10006406c02e80471a9e063402b8d5b04860642070c05701c2356a02bc0571ada006400182ab0466456c02b8d6d008e353c0c6805d03c2358c022814d08ae11e423986fb1aca359c3b2838f1d2a0f52070c0d10486038c6ab80471a9e1c040f08d630032000c0f640d18486015c6b680e31aae011c6a7818d03c2358c0a680cd003e029c15b82b11abe356417880e106260a8202bc0e31aae011c6a7818d00ba07846b1846900ae03446ad405780ae07846b180e31aae16bc0238d4f054a45ac6ac405783c2358c0718d570b5e011c6a7800302a2015c12181191ab60bc46af8185853e357202bc1e11ac611a40718d570b5e011c6a7818d00ba01140a68fab0df61b743b281851ab6451c02b4185808e353c0718d57030a35741788d5f02a2000c14f418583c20d346b1415183c2358c23480e31aae16bc0238d4f031a01740a680cd05de29b408cc1e11ac6011c6a780cd0032000c05580910152359c238846d1ad21bf46b240e3803a054407182431a6a356a071c14902a2038c00e81190541038e0f08d63008e00742348d6d056a038c12241518526169c0c28d6b0b7e05440f08d631ada0d3623482a1808e353c02e818d032303340a68a6c82a307846b18d6d08d2011c6a7818d00ba01140a680cd003e007417781911ab6090c11e8fb90df6029c79d876502a2143c2198d65071e0f720c2c14903c2358c02380190006176c15082b5030a07b622b845b03d9061602381e10292176c15082b50466353c0c6805d008a05346318eaf030a1c8a150d0772092174c33780e8853f0da41a941e183c20f9400981fc845f011c6a7801900061d1c0658d5f20720bc46ab41e1803e1c0c0238d4f029a0334009809b08ae11ec23a846f1ad235946b3819500c2024454381230ea906ee7888caa83230a9c0c2c01d022504b60a680cd003a29b408cc2ef0481038e1718ef881c31c4c0a5872f0e1e3c340f882f10e2a08bc160859c808f011c04c80130c6d034612185af01a2355432191491acd015e6638cbe808f1c6c0708d6d00ae00640018047015202ac0dd8d5701be354402e814d0b5e11a40398d53030a0c4466440e1808e18ea02bc1191abe06ec6ab8057032235b202bc0e101c6011c00c8c0f181a06ec6ab829f1ad616d431c40478232357c0dd8d57008e037c6a8805d029a006404d84570526015c0968d63032235b41a6847f08f20d746b34191a28e0a82096c1bb1aae0a4c0f08d5908ae026c02380df1aa201740a6847b08ea11f46b48d651ada064428c86fb025a0e2c23242a19aba1d2c6ad405783c2356406f8d5101c6015c6b1847b08ea11f46b483e11aca3cfc6b640578542359c0dd8d57052607846ac8457008e037c6a8805d029a015c6b6847f08f20d766b48d6503223a54796405783e2115c06f8d51029a004c65f85af0e4a34143b2819100ae35a41c784771ac90a8614981e11ab2115c04d81191abe06ec6ab80df1aa2053400c846f069a11c46b18d6d1ad216bc0c88d04852702440c7c4631acd015e22b809b07ae0fb402b411981be3544066811905261c440c7847f08f20a846b4431382a2118428784331ac90a7e001824b22b6356a0c7c2930e22037c6a8818f019a007c14f83131aca3aa428781508627037c6a8818f05261c44066851502a10a7e06f8d51003e038c1498711019a35a414f82a1990a359214fc52108650a4e08c823301be35440c781bb1aae011c02e80e301c2053400f8c63052635a414f845b09c6358a14fc11901be35440c7805d029a06ec6ab80470466318c00c800308ae07b60f680a88527303c606845d08ce358c2e29161196908ce00c80030156024405484731acd046606f8d510376355c00c80031ada046405580910152359c237847108da358c6b48d650a3208ca11ac2651ab108ce60886550a8d04666b680df1aa2063c0dd8d57008e01740a682331e963d1c08c84db1ac616ec3a18d6107da3daa119c0e101be11ac2348d6909be358a0ddd14d037508b62e485d10ce907b60628d668377007411e414d83da0a3c00e823d03da05346b682a314c105360f6828f019a0074116847308fa11fc23c8d671ac635a46b2814d048a0bbc74a81bb1a9e0f7c75886d4837700740f6828f029a09146078c0d01c60c4c1878d5f219a06ea0a6c22d0b4e11e46b2847f1ad211f46b181ed051e033400e800304ca356414d8d5f06ba053417786fd1a9d08b60f6828f0032007400180a922ce08fa114c5c70b9907b66ab82991ab20a3c0f0c01d04c9073e1708fc31f9506ee14d8d58835318fc20b8d6a834f11f400182ab22b600443f48c771ad5066e2d385ad1ad6105c35240d7856e035a0b9c2ab110d042e67b83d481ab1b746554003a28a000c6b184030139024605a81fe800702446a78003026a0272001c0031ace116c0488d4f0342354402e81830216355c023819b1aa602d40d38d5f053e3d2c7a380b387da105c2068d6b0e56358204ec09700a902460018d6700e6354c05a845b0216355c0238183012e02446af81a31aa2017404e80b321923d2c7a383db07da0352059c10b1aae029415082991ada)) (q (ReplayFast.packedGroup 6 0xbec11c8ee721e24224511414d8cfa27ec2fb864f0d3a1ebc7688feb14ca139c5df8cfd01d603c407988c312d2075444e8b9c826f14dc5cb4133803e005c081412f81e203b44a8412d8802170c40740498092363c6c082691b0d048635986bb06fd046624b8454822b069473c408fa1de023a089c4af0cfa10741cf8ac882170b7c85f40ef8c46178c32340e38c361112070c39f08321df206bc0f51139035689185390a6a2f1a068c67b0d79033630e9072816711740cb86f08123111c7ec4073911e22a41a1889480af0cdc1c14049809239341368e3a809309bc1358e3680332e0c5bf400b813208f2003c6231421001676b823e8007015c2d38049000600646ad40038092015c2d3800b1ac6001c6b680051ad61fa400180731ace11cc76e80a91ac20ad415883f10712355c6ac824b0e623402039c0052261015e0028d6b229e002c6b180051ad6015c6ab85ad000e35b43f480030032356c322824b1ace11cc76e80a91ac20ac41f88d5907b2340200cc00b1ac6001c6b680051ad61fa40398d5300060024155801905b2359c0548d6506be024422d83f308fe0e3c6b483d7031615643b08f470b4a1dcc0e3849102462aec02ec0370099015e0058d63000e35b40028d6b0fd2000c15a907b009202a42398d67025e19147464049800a4592005c0051ad6001c6b681a71ab6002c06287208017001c6b681a71ab611f40028d6b0fd201cc6a9800301520a3c15a82b1056e355c6ac8d5f049607c400585a704623c3439c82491aaa19148b081b88017001c6b681a71ab600146b5800b0e41011e0288a152281002e0628a06800f063c0238005809235b40028d63080a16f400b81fc800b01246b690e71ab63d842318d67012201cc6a980051a9e061c022845b082e001c09190dd1ed63ae46b08d5507de002c7a58f4700ae02340cd8d568017017c3f38d59048e355c2df8c22800f01cc6a980051a9e118c6b3809121ce356c7b0841708b6061c003805d0015001e8738d5b1ec200146a784631ace116c0398d53030e024420b8007021601761f78d61228a3daa024d0e71ab6118c8aa4005800a359c20a80c5228500160398d53000a062c6b484e31ac611646758d64800b00140398d531aca116438d4005800a356c0398d5322ba000c00c8d6d000a356c06181a9026a015200cc4790556456a002c0050006303c60680191ac6357420281330b460484029809b09c20bf400b85c0803300646b08037081e357409980528033116c7b080731aa602441f7838909ae35a42ac8d5d009201cc6a98005000604cc7c08d5f07aa0d843b08f470b4a3d2c0e2805d0031023622d83ef050d015e22d80550e6e014c04c8d61002a0fbc1c4823f0b4e0f5a023c63f1ad500668ac8d50801b04dc09084d309ba421a004c0cb02e5001600f81e11ac6015c6a8800508ae119c2308d691aca146c219400583fe002406b80051ad2003400c8d5703c2358c0238d4f008a05340668013030e02ca004c0191aae07846b180471a9e0534068808d01c235b42d780091abe0aa41578d5b1ab2451c3218d011ace1c943b28c110b7635942158d60811b029c00c8d57000a35a40f08d63008e353c066808d0122090c6b38d5b045e0aac15281151ada356438285af01a9038600c8d57008e353c0a680cd056e0ac46af8d5903260bc483e40d18032355c0028d6900ae35440238d4f029a033428d8d6500c203440708d6d056e357c0c9902681c3034402b8d51000a35a428d8d650a1e00646ab81e11ac6011c6a7814d0b5e00242128d5f0c1e0abc6ac40d1814e00146b480471a9e033404680910486359c6ad822f05560a9408a8d6d1ab21bfc82980e08033006406882ad1ab2017c0a682a71ab6090c0238d4f0566357c0c980cd00262a1c09186df00a5038602b8d5103c2358c287851b0e163592068c019054e356c12180471a9e0acc6af8193055a356402f812c803300146b480571aa2039c07280471a9e0534066801d181e303400680191ada08a406b824505de29b40c991631abd006606880571aa2039c023801f0026006400e8c0f181a08f411f907f0b7203bc0f540d1800a35a400c80031ace11c406280a8801b006400180ab012202a42388d66800b00740028d57001a0acc08980051aae003415980471a9e06540a680cd01a229b402f88bb1ab1034600e80e0801b00146ab801d001a03441218d5b054e038608c85a7047d03466af80d103c2358c06680471a9e00341ef87070eca3d140028d57032a015c6a880e5008a053400e8a6d22ae001c6ac83dd055a169c3ec824481a307846b180cd008e353c00683df0e0e1d947a280051aae0654022814d01a229b48ab843c81a3015c6a880e7181e30341218d5b054e0c1c2d38118801b00146ab82ef008e078429e80571aa2039c00e8d19048100160238d4f000a0bc40718d5e800b00346ad81e11ac603446b685af01c2011c6a78195029a033408c800514d9038e0068d5b03c2358c0688d6d0b5e038400182ef030903860238d4f019a0a941548d591abe0bc40dd83de81a300346ad80471a9e06540a680cd00060aac11980d714da034417782f11aa62cac6af40d7803a017c11a40d1801a356c1558233008e353c0ca814d019a2a1c53690dd05e2035c6af400d808e353c0ca81e11ac601140a680cd0026090c0068d6d01a2) (ReplayFast.packedGroup 6 0x22fc076895c845b14ac4b341ff8a5a253a0dfc1bf0a7214ac4b441bf977e14bc4ae412d8bd62e02089c4e7122d0356273809d0672245a04ec339066a035404e890f09ce14e4568409d81aa13cc27383390b3a0ce406a90a509e602743bf84e709de044c2a486b912463b347f787af0ca60b7416f891512221ddc26388fd074a1a4c20785df1235044e27381130a72226a089c1b309ce152425a853916123b3474e8fef0f7229fc16e86db0d261f7c1b28c8b067a08b204ec33909ea035427384f309de42943bf8549066a12d4089812d0d261f7c6458333013906660cc80ed221102763bf82d9013a430a096c10506aa0cb48378dc7025a066645e80f310d504b63bf855722a6066206ac335067213d406a868f0d2616ec0ff812d07f606fc29a88fd123a0d0c12485e709d224420dfc1bf07f704b419a833901aa1a4c2dd8ad512322a0c7e684ed113d07fe0ff83fb12e22d645608fcd0b79035606a812d8672248c29a8b1e81ab04b421280d5037f0cd419c8535121d053e276827e81ab12d406a85210a7a13d419a83390a1e109429a8531122a1f4c3ea891f1d9a1b9c58781bf054618cc1a28c6309da1c440f2885f029e06f41998e06884b12d406a85210a7a0ce458d912909d23fb457140d58672035469d812d084a0ce428c85350a7619f425a912915e213a420e87fd15c60e7c58b85f115922c6a28cc9190a6619f425a9129122613a420e87fd12220e7c48d85f11592247a212c12d0d721abc25a833901aa153c86186750ade146c69d83351f4e10944b9853112ba13a420e87fd127e0e7c4bb85f119c910967d384b50a1e14d429c8bc909da13a420e87fd09aa079443688c916fa0e7c5f980ed0b1217c47698db3084a36d20ffc97f0a6a2fea096c33909ea0ffa089c97f0a722f5a06ac4b506721dfc2728403022612d428f83390efe13941cc847521721ae435781ff0bb6170409682dd2106035434e87af1da20ba40759129222a0614200caf10a6a244a06ac4f506720cd466a80d487ff2c741fdc53512410fc62998a0483ff0ce43bf8c8b022612d427284f5066a07fc16c8147066507fe25a83390efe139428f8f6902261ae43578c8b07fe0e6485c90c301ca420c26e80a3012e02040ff84b509ca147c23a84a483ff0cd435d81fe85b31ae4357856283ff115416c8685050504b61cc84750efe04b42e085190629044e25a851f06721dfc27281131ed1055e2ac83f082270ce425a877f09ca100c19c84b503fe055c04b851f0efe13941cc847509ea1ae43578c8b07f617041728eab08020cd419c84f5022510063ba8cbc87f70ce43bf8c8b066a12d40ff81570a3e13941cc84f521721aec1fd811382262c8c2008b16822716bc58e8b1f20ce19f47d180eb15c617c48948113163516f627688c68b5f14d449084018a6a23f449185351d92243a1fdc7bd0aee42bc34284cc83ff12d428f83390efe13947b486b90d5e12d419c90c30cea05643bf84e507f610040ff43fb8b7a16ba0ffc3e507f607fc76045bd867213b489445bb867244a227ac4f1067213d427589528b6b19c400244f589f213d42d745b393da14e4472427fa24a14e4298892c83ff1ae435786b50d760edc0ff827f08a916be35d85a599763dac3b48454845b1ae4357822d063d168e4918539161116762ce891501e2217a2cec0f301da226a2c3c91f01e62c122b1c22d0635155e6e38e1b024a37ca2a3c863124a06f449d45198346430a28ad0e502b114268528549033215b2271cbcf0a7225da26fc6670cbe19b433990ca89bb19c4333866d0ce6081445d8a0f0ba90576072815c89a740dc4fc42b18d060ac224fc67b0fe511fe214912688fb067c2b1443d803a10f2238c3371de111862308cdc88cf032c1784465818630ca231c0632089066e209819a8343068478144598cc219a431a85d708fa1aa475b8f3d00d9115e76c80d90d5e3a94032801f211e2f940c082a9209d0ff61fe860a888f0cd485e443d80261b4221dc6af1e0d103e3548c9a881315e465c43ff85c23f2a1f8c6591a490f8623a880f09a208b42e0906087bf00fc76543dd854e2d4a1edc619092e0f661db844c87af3da43d143d58576120432543c3a10634e21d0c1f7141d097612e8272871f1804344438b8eca02320bdc33702f50dc626a835d8aee331481985d286a708e4103434d956a1a62189c5770f850c4654d828c860f18943158c0485fb30243118c0a85f7186421483b308a50bc623984a4856b050402a42b18aea18c42d942ad8a9e422a150c57f04c90a7e3128f09191d07f626581fc8527031c0f3428f8bca1a1a143c04109963af4083426b8a6a23b2002c31906360acc002424b8a662922124ccff0aae32a2121c2150f123b44887858a848318c482a4235a1f226aa119cdbd1c1e36046f38e3f1c8210ec01341eb87ea07aa118cb09045f14c458f4229960e14c458e41ff876e2ffa0e3c15902ba069428f41c5838a071c4ee41fd80823ce41e741ed80d609ac63d41eb887e161c5b441e1803a00847c787bd079d071e60d81c5074227420e2cd43183506ee43380f301da22e20d4c625207d05ee1908c2c807305f401c817a834f00fc01d817e803335d400c419b827a3d920c8c03500a5063e3d2848283171e247688c930b1506161e1841c82e715dc2ff9012829b19f40a68bde82a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c000830905de172401381511ca636646e68df91c3e09bc3c5415199860f841194027861e173c000830905de1724802812d0cee0c9428183e10d661ad471a844f051a097c01381511c7236ec7068de503da1e2a0a8c8d302a207140f5824d1ca1054670e816b1b91009e6cb863f1b3500960a1802b008e02342e785d10b92051c005823905de3b6c091900507d2046c27c87d9031a197c01284f309aa150426e812d05060124056802708aa3da42dd40278d76187c0c08435004e234c6cc816b1c3d00960198589012a0142005c00b0ba2051c23281510b9e06340a184d1027e32cc35886b9070d002e2328edb008e00ac86a808d200a051c27c812d0092048c0c9800b047a009401982b31ca636646e68e57026a050c26a8df91c3e398c0ca83611a59064e023802b011a40140a3815109f204b489d85cf08ca063476d90d50506174400a8ed700a212d40628eb7089e16ea0c6c001211d0546053809b198102b6001805b019e373c6ee8dab1b7211ac15180ad05b5009e7078dbd1bce009c6c0412d825a351c5c085ef13a904a66ce8e290f1637ea067ce051c66369c3c58dda81630004036408d806e0fe4046814700a5023626d83f9006e0e44023802b011a033c05883eb0142029c12284ed03c104361348d7e8163033c1fc8037008e00ac1c884ed0161033e1fc8f6a81630f3c1e5861919e5023601b83f900a20e441fc8693006e442c04a809b21060fac18c82390b921a1a015c03503ea151420280510016064404a80990136304c348802b008e17242df83912106008c08b81510b8e3ba46eb402b806a1014028802b013640ba022cda31c021e2c717402b880a064409e808d080a3b6c0c8802b028e3652015c10d011a02c41488035080a014404c8c13032202540fa800b0c0216e409182ef015606e42a2805b005636cc7168c9f019e117c77b8193052e388a015c10d011a02c40228035080a3b6c0fa800b0322014404c8c130c021544148812305de02ac0c3818d1baa374422f843f0056178c094418d830e016c06780271dee117c0c6410d811a02c401a840500a206440fa800b05de03140dc8edb1b3e38ac09e8dd30bc61e2a046c4050322051c01a840500a20264609819103ea002c3008edb0372031414885510162023409e8d97021a328c01a840500a202646098191012a07d400586010a8a06e405580c505de16e414885510162023409e812300b604346db8e31019e11a477b82970c6d043602d8405032206e409181f5006a002c1778051018a02ac76d810d08d2178c32a410d830e3bdc0678dca811b02c41488035080a014404c8c13032207d400585a701560df40dc8edb0716087c1c4808d0ec23abc09e82ef000604343218d7c8713087c2028edb0322051c6c9421f83ea101401a800b032206e402880ab0132304c2d382910162116c30085b90d22048c177854500b6087c09e8147071232746d880cf1dee064c0ca8e212202389a1c4c45b030e3bdc0678dc8843f02341c4875d0b061bac10f826700e90e2e01a813d02460bbc11085830752000c6bb8d8d071604321d4c45b00b60e2470b8dc3030e44fa058c035080a014404c8c13032207d400586010b4e03141be81b91db61a0c32c83a91bc235bc6f7813d044236a42cc816b1bda02c43c6808c875300d420280510132304c0fa800b0c021a0c32c85a7018a3b6c11085830b321a247018d731bfa0e2621f802b07de0e24046875707511a2601a840500a206440a38659018a190c6fb46879dd2171a341c405032219640a38df485230a4461d438b87161c1a32ace311b4a04f43c58dd8852322ec14842978612171a148c267006a10140c881f500160bbc1be81b91db60a4409a865485230a4414e82971c22360c3c5813d1b7d0a4634182911b12384c09e878b1b811a0e6c88e19027a1e2c6e24655880a0df432a8deb052237c232cc035080a07d4005811b03211956202837d05460a7414b8de91522392a31bc187032638920c6ce67087e3682038ce0b1cb2387c6cc818d00560594038463393c217bc5d546319cde10722e3d0230d45101620681f5080a18c42e385bf03ea00d4748823f022e088404f87a521b5171e31884050b8e3a440fa908d081a051c85990da8b8f171c318c40500961db2309c6a90cea12ee25e84bb0045171e20681f50b7f00d4110857721b500b66fd8e011ae2377c6d58e05005a37fa202c035009a0264609840d03ea10142df85c721b5101620280470c2510167758035009a026460981f5080a0882309c035009a0264609840d03ea172486d460183ea353411045e7932a0b144e445e384ce30ea2efc753014e0c1a047c08f00d9173634c87af0f2e0d341348612853300ec110425b8a663eb20f8c1f10532096a202c5ff1a99011e202915f0b8600840238099047d171604b80a5094917068018922886f10dc30845bd9ce239d436145bb9cbe36647278e591c7a39fc52845af88ba11ac734459da0c21a3c76b400b801601422c4c03321fd15be41d82b88ac714ec29b89388aaf399472d8e448a33263c2998988860f032c25242fd860e0bf227ac85d04a510960d284771db2007c82143fb810618747aa43658d0234221aac64f199506e606081b882bb057479281a30f7d0cb62ff8cf285b314cc4a440d58a5a251204ec09d0672035488e42499e02) (ReplayFast.packedGroup 6 0x7a21b8c695053213b4256868f0d02153c2bb867b1f8a335c0758209083a33cc80f83710d5a426424f84b701ca0b947b4859d0f023f4c54643d599c6185429e83d48afb17d42ed84050d2a0a642a7823c8ab324fc29d8b6c81a31874068454f8aee0bc2292c4ad0a3e149421f854f218515464b0852d128d15162978b9489bb2c5c2998af288b3116487b4405880a17d42fb89ce897300f48584473889610ec1114405880a17d422cc2090002335c8144405880a176c67986190bea14dc56f4437896a34e2218c5391f0d101e34082df18e5101634a812c87b314dc2968a5487130ecc89641a39846068a1bec03b007e06021aec5330a5217d45b2418f81f204040c742f1878244b2023c5db0c32011c5ff80f90a8908e633c840f0af6429a111c6c91d0d04ae26e8ba10a6e2f0a000c00109ce17dc09541ef8bc227aa095c12b002213bc000412b800213bc095416b8d5231ba095c16b032204aa0b5c4f3000104ae1b087e90bb633cc80286ad025605cc1d7908302d506b6802840705e105ae2bb86910cf21fa42ed83e50b8e08e466240dd81ba41c2095c2230d2a04ac19983610bb633cc30c90050d22000486281ad0aee43dc80290b103b607bc178412b86c2176c8028cf30d5a15dc33c87e9025605cc1d7908302d6171a178ccf30d660dc42b6412b82560d820d6c5f50359088e27b8222856f0adc4eb853b11b90ade29c853711b505ae348823902d60df415b831684470d842ed8cf3025718642fa89cf0a6e2732000c001002213a4095421b8bc221fa0d1c23f054e0a12095c00101d317dc2f089ff0a6227aa008c5f513a500061b080010aee1a443f485db07ca331411c801118fe0d7477d4011880a120a000c01106c2027409586790bb615dc87b82190fd2186c5a184ad20fe426c26683c1086201b48578023023a420c34884cb06e212e407487df03460fa422b8f3d00021752095c6950a1a051c08d801106c2176c2bb90f70432186c266821b0d221a543f4857d044619ac33686a90fb20dc43f28eb70256000413d83e708a21162111c5db06c215dc00890f70fd2086430d84cd215e19e483a8023076611ca008c3610aee1a4433c87e90bb610dc0e08edf05e212b41ec859b0086088c83f801107110f6633c87e90bb6133435683d885e30bc4251c6950a1910de1b085770fd2176c29390050d5a128c1da849f05c210da251c3610aee176c251852685e313b4178836109471864239c5f516dd10de2bb83c7086d0bc61b085db19e615dc26682f11dbe11660218d3085e30d842ed8cf303821fa41b086790bb615dc2668cf300860ecc8418691004600440b58cc508b2136210dc3610aee176c10d861b1dba133210dc5db06c20bc410d8d1b09461dec1f28d4c85e311bc2398d4c8437176c24e861919e615dc8968043043605ac3bd82f08a8b176c5a186790fd2133433786690cc60f622a1c0f90839150608e831e85b30b644b6853b17410b6629a82d88a1f3dcc1444503a1062f9a18cc6710cc60c6c28183188973420c01185c709723a9407445038022423227cc5371291137629885331715134629d8b88896f12b4272447b9a7e11dc22d447583960cdc0a98039011243a2156c4b5055911a60e5838088bf200c8718d3e88b712bc87e444f8a6214dc4ed443f8cf61aa42578674886f19ec737907e861b19cc18684e487f3027414543e38bf60f8a1f5c52b0a622c2a1f1c5f114150f8629d852d12a10f7e29b89e287b30f7c20e43d588321e8a1b0c5eb06c10e2622c816a86c31a5409684ef07120d821d4c23918c90e2e298850113d10e262fb8695025a14c427489e886fb1a442ea8c6507c618ea1b2c35101510d862fb89fc864b17dc4f442db896e34e20d6c1ad0ac62d8a159c6251fe50a8e19c85ca853308d45744297952614cc54a4235846a2b92148cae30a662b7a02bc6c903b6015a126c2090499077636481dc831b18940c6428385123aac14c426f840a098a134c67b1d0d09361cf8adc848b23fc29a8a94847b08f429d853516cd08f649d8533126d060e0c1817e847739e4874423387aa337a0e2cf790e12082407581c4843f0e7c0facfe50f6507ae10a898683d32d9c2968b74838b22747bf807483270ce40c9417582ea0a120d1c1a31fe106e60d98366835b14e429b8936832b18747a641938c3a020c145418d8dc61b4c3244183a15a06020afc189069a201c151845f016a057a063c0c71a1d05ae11c905682cf0b7c0758d0882cb17ac82c41638d920cdc7af415d8c320f620abc57321a50546311901482530afc056c5e10159044630d9102819f152464540ad8cfe188c1a6408d85be0d9203ac3390106187414640718c46191a023c6190782348a022c0e7200100b62f28e548057189c2428646804b10dc32340118af607d429340038006059c0b28db68007000c0b18d788017051c09185cf0056023402390051db6002c11d802501863c5c16b805106be205413383350022004c019812d026a050c02280a508de11d423d818102b201c40164045828604d419a826705de048c86384f309aa060c1a88541035a02b40678381025216bc71a815d0a1e011408880751af6055c6b841118dda1ba47a281e90222150c2ac8de2804b050c09e8024804f04b468b40258016009476d8147011a011c0158027018a11bc6934027861e)) (q (ReplayFast.packedGroup 6 0x113c01780110a9f1a0434b87b90db61ebc76881c50a9d1b0e01780110d021a5c3d78ed11e462b4235ac9c30a622702352c89d018f01d40638192853317fc14c402f89ce00ba343cf790e1208240758686805f1a040088697001e00bc22787af1da23de4384820901d634842c44687a19e0d9e1dd8f6a805f139c0174325890e0fda10fc3c119bd00be00780110d021a5c3d78ed10e123de407582091a422d3c39b8802801f003c10f802f00221a0434b87af1da222dc384421f805e004400786810d2e1ebc76887890d6a316a007c0110d021a5c3d68e73001e0c94017800f043e004434086970f721b6c3d78ed106ce1a1c7918fdf038a2962343c02f001e13421b3cf2313d10c3631381c2805f139c017400f8022003a10fc02f061a139c10f430d802200bc34086970f5e1e24647839f18b608242b987971da21a1c34482130d021a5c3d787890d8613ec352402f8d2a0044198802f06ce0794375810521f20c3445b8dae8dd71a540088331005e0794376830d0dd51bb634a833121f20d9a375ce1f0dab13a4305436783ca06d470f81f5882e182a0bbcaed09122bfa017c69502ee07d41b3850d0dd200ba2dec0551976325479341f580221a0434b87b90db607d487c88c52056156c66741f58d021a5c3d78ed10f1221f4647838d03ea21e21b3c1770daa13a400886810d2e1ee436d82c706ce06f487c85bd17811b5600886810d2e1ebc76884e90da905de00886810d2e1ebc76887890d0e05dc374c055192a030403b417789d2004434086970f5e1e2476886870f2e05dc10fc21f168d05de2f481768dbf3b4427386dd10b6435c43c46dd98ce3c8c46e46d98d2a14347688f790e1208240758d210db2319c29d88768db3238429988da8dab21cc79189ae8da7040407c87a48da3337c84a80cc8d6b084c1c6887918ce2372007c6810d2e1ebc3c48c5b191e1e5c3d687451da23dec1c6800e82ef15cc34086b509d205dc361c9c10a6e26fa35ac57302ee1a964df8c8913791a1e34389c51fbe28ea343c98518b508ce1198074836f14c40db463b8e6a191a2cfc97d18ce2342289cb8d0a662f1227fc4e909ce1a1c0d784ff0b1107fe29781fe8957122c5264071891601c221bc53116790e3673887ad0d020b7c21b421f80221a0434b87af1da23c8c45740d3968e3dec51b402f805e139c11a80110c7628b2017c011043d003e01787950ae61a0416f8709041a1ecc67c838d01a6003c2cf872f0956144c82e8763053a3ec2351cb8d0a5a2eea341caab20b2284a2f4ce810ae62b242e7c209073e1a222c2ccd719f6042c10480eb1a4222aa264c5cf128507d666b839f0b0a07d2186c6831eb632bc5aa41e18cce0c3200dc01b03c112c61c487bc81bb132406e447d819211f221ec01f08790e262bc8388876312c41d843858d5e1ab414dc28d070a0a2a085c681021507b615d81ec83c300540f041f3853607ca210c5e908411a260c9905f0ef91a1e65d81808d0724bc43281bd12d5087e34e87af1da21e242b9821f191d19660088f5888f7005c04080411ea9116e22d842d014a042423d445f814a117a260c675072e132486044378ae62b2426085a086c71aa461a843682bf057c1b1465597f214c45ea463f955614c455e463b8d021a5c3da86e31cda122c58b43eb87d62bf42948afe8c6f40ec5e046018c4a1e7c3e2879b0c9111d648f853916090e2e485853915590d861b089650a5a252a1b0c52f0a762e62074c1db2162036487440458d5a19d48358044802317842fb80e90002269400080e9071600442fb836109f6346c4cf853713390e2e2f085f701d200044d2800101d218041b080111a36127a074c01109d203a2192c8cb115e407446640e981d217dc2f5801108ea0e2c19245bd8a62101c46244758022141c192c0e90bee17ac192840710f90e2e1c589fc889f18942de421b812e11d2074c011043603a20f7c44f13ce14cc4eb40e98bb600440f780e9077618da0f7c01103de086e2ed8cd70412103480241ef8bee004410d84e903dd086e2038507043518de67d8cd701d6082420e866f090506ae0d588328aa3036408345458aa214ec2a2461f9316024c4e0460189d200422f1c0eb100517462978b848b931724298853912d917265e1853512ad16762ce85c911b5173e29489448b9314b446f459d8a7614bc4ec44f98b3a1fd427c45c78b8e256429b894a8b8f14e429d8b8c8b7f238c29d89dc8b772a7c29d89088b732f2c29c89748b5f1894600429987ca42bc2bb900705311346580853715e50dc61b884d08a8719bc2a187a489a313444aa459d8fea255a2c4cb1f0a662bea2becaa50a6e2aba2a7cb090a6e2bea287cbad0a6e2f3a24fc49f153a14dc55444b7957e14c4556449f8a6614c454c435d86ba14d429d8a9c88b311644ae8537129d116629c853b172110c67b885390a6e249a202c431155214d4481425b84b6276c29a88da86e314e429b894686bb2404299890685cb0b9454c853b12050b9629c853712010a66347881a83d3277c29d88e4802307a400840478782011a14bc50f050907a60f485f50d2a176c14c857708b102ee05d828883d307a4273840483d317d434a800106ba176c20282990a9e07a425786a90d2a0a642a782970aee19ec347849f225e10f41728eab19e61aec1b8435d880a139c2be41e986ba) (ReplayFast.packedGroup 6 0x13b425b4189955e14e448640b5816a062437041af801e13cc0d741b3858e3fa20d7c1b3035e034c0db81c394fe14c454141898312070a0dbc01101a6003c1e081b701ee08240e289071faa14bc07588031561071629a8529120a03fe2f18fd481ef1fbc69087c301ee03fc3d241b7878203f44018a810a522a0a0d9c1b301a6003c00884ed0c7e1a0c2b981b70e9d06ce0d780d3001e0044276869d0f5e1e5c3c484050c7e15cc3a785cf191d06be069800f09da127a079d05b0d45034e06980f30d02004434c87af1da206ca0b3c5130a6e06ba0afc06700c6311a079c1c502ce034c340801105be03cc0af85871a11057e16f8681002234240f28cd681e7034c16f81670d02003c00886991a121ebc76884ed045e03cc0af422f92ea1a040088699043f1ebc768802f11c907160b380d3001e13b42e341678d0200440b386990f5e1ee476886db038a003c27980d3043e003c27681af1719087e00784ed01a614cc29b8bc4835f14c45d141678d02003c00881af03aa059c069800f09da2d2c29b8b3e835f034c00784ed169614c45ab416782ce2272069c0d309e6003a069c00f09da034c34080110d321eb473981af203a08ba0d7c68100221a643d68e73203a2c220a7c06700c60a2a069c00f09e6003c27680d300221a0434c87af1da2053c29881af1471053e34086990f5e3b440d78a3681a70d04008800f01a613b40a7827f0aa61a0434c87af0f6a1eb476886cf1ce6087c1a38539126a170440943478d021a643d68e730f6a1b8c494882f105a2d3459a86250d82204c015834d0c8e0d241a3852f016e0ae210fcd1b043d053e1a080110d021a643d78ed105be34247bc80eb04121a92069c00f01a613cc0a740d3801e13cc00784ed06821a0400886990f5e1e5c06985e9089d034e5a380d3168913fe2b98ac90b9e316a227c53116a90d0600784f3001e13b41a0844f20210d0600784ed067f0cfc298853716790cfe84e8b44866318dc81d8bd8861b313441c42f794ba3f7c4f842f38d2a182214ccedb0ef20a32123c53315d9087e10f90d716920a3c4e042338c4a31d210fc8d9051e24c20dac61919e22ffa0d7cfdf0d69034e34086970f5e1e5c76885e90a62034a0abc4af1d5a34fa0a8d0f9133d003e0078a89001e22940d7800f02ae004434086970f5a1d143d78ed118ce23940a883430b3d06be0d780110d021a5c3d78ed1001e06ce4db8fdf145d06be0ab80110d021a5c3dc86db0f5e3b440078f23035e27b4163904717a906be00886810d2e1ebc768868702ae004434086970f5e3b443dc86db038a003c791815f0e1203ac19c84fe82bf2f2c01789ec82af004434086970f5e3b4400789c702ae3f7c51e4157801e004434086970f6a1b343d78ed102ae3c8c3848f79169603ac10490cf1a420e7c1dd8b3f064a2cda0abc9c700221a0434b87af1da22d74017c2131ef1003e008800f005e224443882c71f7e224a017c02f001e004453c869d0f721b6c3d78157036606bc3fd87f914260b1c6678fbf01e20d540af41af8022055c34e87b90db6139c0d741b38d3a049e3da8729024d06be0d78f99037a2a0a0d7c1b5142d055e4c082c51f7e269a093c2c1041e094a017c011005e055c007869d0f6e1b944cc8127058e3efc4864127836603b4093415782ae00bc0078011043e1a743dc86db067208cc1238083133240ac6678481035e3a9c44e855102f9091e4ce8247154908ce21a85370afa091c4cf421f82ae0044017800f04662664163902b1f7e120410f8aa4848f0b1c7df423382ae0044017800f04660b1c81580ad1f7e121c565855d152d08ce4d390171dc906c64d08531133d055e008800f0362055c54241b5837a333a0d8c69d0f6a1b8c3d78789134615cc3a78c8f04120e7c119899d191214cc29b899b134213ec4cf402f94f2003e0d8802f001e06d400886810d2e1ee436d87ad0e8a1ed437187af1da2091c29a82f305321b7a179c87b05331c240b68cce848f1f3442d87cb199e0544163902b0ab602d41a0833f061a19220f2c20901d634820dac8610a76161429c88ac836300bc00780110d021a5c3d78ed10d86113c12381b503620044340869705e61eba0dac69506620b5427381b483733f7c47d41b58d021a5c3dc86db0f5e3b440f281b5058e06e470a81bd1fbe23d20dac6810d2e1ebc0da86d8848f1b0c0178011048e113c34086970f721b6c3d78ed105e60b1c0dc8f2312b9091e008800f005e1b0c27386950662091c34086970f6a1b3c3d7869505e60a3c2e482990a190bce76886dc848f1a0434b87b90db61ed436787af1da2091c17982c7205606e466781bd0a8e3de43848487041203ac690894485e71a0434b87af1da2319c46b42478aba06d4163828f0372436466741b583ca06d420b8e1e80e73aec029402f801e004434086970f5e3b440178073089e091c4398fdf1119091e22786810d2e1ee436d87b50d9e1ebc7688247051e40ac46782f31166121c0e288b485e715742a74247889e2212039c02f002222c40398ee48417166466f41518d023de4370824705e500be00886810d2e1ebc768802f0d86113c375815103633c8c7ef8a5c82a31bac361802f00221a0434b87b90db61eb43a287b50dc61ebc76882df1ef23c8c75f87f10c3e262c0d88f9d202a082c0a882f70c52189c38c46eb8d86))) (q (q (ReplayFast.packedGroup 6 0x81c0d0418f8d2a04dc02483370c12003c17982b3061a0c040c74303826e1a54007804905e60c84304830d031e0f1c1808527092610f472443018d5a0ed41e385930a050bce19b86c902c6315c02b82f906060bfc112860905660bcc0c7c4830cde063c20e42f38d5a19e41e385930c3d04de09b8400856719e429386690d7904de27380498d2a003c09b82b30092182425183370236074c5d280ce85670124007823b8d2a0776190850c82ef18247a4803d216904de0248952819f0c642934049801e01240b1805706060c040678057067a2e7478a813681d3076c074823a80931a540bb81dd0566120c33186790d5a186c337826f0c123e14008804903c90ace34a81770906198c1cd877f019d07760bb82f3091905de00786791d7a13e419b816303b6015c088902d05f20c0c8388f1b09721d7a088c32103b9021e85285150a11003e088800f14fa14cc541400f89ce044424f8111010e003c19b86c903b600442be8ea10b8104460bb811100221a0434c87b50dc626dc2c489ad056626ca147c9e70a5627ca13fc533135905de273817684973a840794177a14204460438177001e0fdc14780110496186c238827f0c36003c0888471226e0d341dd8ee2869b038c36990ce849719541258a5e851f05dc6268087017e10f43d284af0d520fdc00783370d02004434a86970f6a1b8c290861b0222038c87b83bb076a1824011834d0a660a3a1a6c6810d1e306414282bb15e23a141a68683090e18945bc45218caa28942998a2a87ef139c0bb424b8a6614a45254177810e19e4125861b02ee003c238827f04462e1a1aec61b0af61e9403e8446851f2bdc57d8af1051e18947988af5065a2b7a0bbc01104960d7434086990f5a39cc3da86e302ce404467186250c8e05dc2aa853715e10d7604386a90c3619e464c800e84971a0462f83f7049614dc1ae43f7810e003c0ed86c9066e1a541a484f3065d0d762988a4c85cb0eec06a427f8cd2038c3ba90f6810f021c1728087016a004434082df0d321ebc768835d0d920fdc290853b056e09fc7f586a918e22922290c08707ee02d41ae86c900221a0434c87af1da219e446e8659066a186c05c827e87ef0d7400886810d321ebc76882df010e02d486b86790a6e0adc6c28feb0d5244cc477435d92a6021e04383bb06ba186c20b848c864b14ec46a40d58bfe4012061c0c30519021e008869d0f6a1b341ae861b0d2a3d241cf84e7010e08f424583f6810f0c94008869d0f5a39cc3d7879706ba186c05a83350d2a3d241e3808704aa139c5d180d507aa3e9a192c4e7047a1a541ae861b1e92004434e87b50d9a0e7c192425d84ba1d021aec01109ce116c34e87af1da20d7429088f50a7629321aecfdf06b9116e273825a826704cc22d40d581aa2e4a342c5550c8d1a0e5be8487174d19664788fdf120519561078fba8957148452642378c8e40542554175984608dc0ba4637858e02b2318c6bd03020754365462f944a3fec57b462d944e2c147fd8b088c532b3c512903d202916ae34e87b50dc616ac568449389261e92241c6090905184e36480b88803445420044f989f2116415b84210b8d179e3a9851d019917262e485e68927025402642078f4a081c309423f89261152100c2010f4a027c11f461f8c3e19d2313c06700c6025404f8c488c3f081c737410fa10a043c14441f18ac23d8c0f845c9858e17222f4c3b303690eae1d58e9a8497092c52b45e38a6614c452445d193de17bc5e645cf851e2c6a2e4c2c3147d17162e289670a5a25322e2c53b0a5e2e6a2e0caad0a6e2a8a147cc590d4e0a3a01dc7ff0075148629a853311dd056605281588937126c2284109a1fa10b480580a5021214822c0c45f21be43821cbc733072e16022dbcd8504fd04de7cb852b026d16be3498549214a1dfc2778c8a8b5b18ac80a45ab864e405451341c58c8e12040e24437886e2ce22d4caab0a6e2a7a2cfc531162d161e56a853115a1161629b8afe8abb3d74229445f9fb23b5422f8ea2812f060c04480971cf1153e193853117ee153c32a43278aba1894193455d97a62f52043c087050908b61168bbd0a5e256a244ce6b0911154629785351725153e3158bf48a8f188c2d7437b86f643a22a1c96f1f663efc7d344a78d521ab403690f1094d136622585c521450f5e26a83d686b316dc26c42db86b20b6c01143c38d1e0f0c27243cf803e0f3a244cb6b09122dea289c5130b5616b472e45139c8616a472344a788aa10ba227c0cb0ed508b629c822c880b188c4bd43e1814e3db21e1d0ef21f50d261c3838110660aa43b34347858e0b144c443418f4a140a05fc3c70202200a04dc7ef0782150a01dc03b1a410216299852d0a76257a01dc7ef0782186477e8f55007618c48898085013602fc21984a684ff0f842e88940845f23c429d8a4883cb079429d90ea83cb23bc2978a4a838b1e243cb8c8f2042417206ac52f01a906de23f9082835f0b341e1416180ea064c15290ca8247055401140d380ea320466f80cd03ee1a148328f40816b034c0d78a88812714d455f400f81a606bc00781b71d062b342a981611012202c547812300223cdc3da87b90dc61b6c0e28a1d202a0b1473680930c5e18b405a41c5835e003c0db81c503aa22740758658838b06dc0d780d3001e2a8c29b84fd155906de06981af001e) (ReplayFast.packedGroup 6 0x1a041d38adc81bf2b1c6308a7081bb139c00680dd0e7a3cdc3d78ed11fbe16a206ed0f914b214dc52740d58e7a1462067c99720b2282a04bc9fd0a662772044cfdf153d01f64cb8f7b141501c61098a0c80930cdc05c400d807200342bb80e30c360cb487b809d0531003e19c816a801b00e400682e5001e12b47b58c950839003e276800d8072003420680d4801b003401c8011009215dc007867900fa025c8028089081e1dbc2a48f6900e23c843bd8054812f00440068039001e19e42bb807d019e103c3b78549012e3da40f08e8a819f012425140978ede15247b48393085a01c423c8f2080e3170c0f04049807201c400780490d22025c0f7862d202214dc31740978bfe07540d6408983de033c163833e80e301c401c407d973a2cec0798fbf058a0f641a34071801e003400884f30aee19e434e87af1da22e1c5b781ef081e0b7419f8feb2056178c2438a4c809313cc4a9403980920034038809701ba0ce401c83bb18560d3201cc04901ba0ce430d8097001a003c33c869501be038c31380890ce2198c2bd84f7066600e418b811d21261e9403e828a81bb025c274800d00e203740b3812b03de0b0c05640df812e01c4024800f01be2e1a06ec167025607bc31b909e817f0474002409780e23924008804900e2003c04b843d061a02fc3d286a90d3a1ebc7688be700620b747678802812f1a54038800d002201243658097067205ac5c340978b561a743da854f0a6e2dbc3718237086d01c62738070811305d40d1407189de012400680110d2a01c430d8f490c36022419c8ebd09e641c40bb818281130ce430d876f02d613cc2b48f49050e20140c040718b5614dc34e87b50dc618a2024c4f909d20124006801101121a5434e87ad1ce61ed4371823d1f5e25bc7d38543031e0b640388129199a00ac16583451e3220f42b740898092004434e87b50dc608f47d3823312dd01162a884c880730ccc044400d801e003401c833701d215dc06a85ff02e60cb434883bb21ee025c1128117008a01940318c3118a501161d786792106011463f40978d661ab41d783bb0d2215dc19b867902f6314c83f908301ba011480f8363012d03a600684e901d103e633786d30839037e0ad80de81d3003427780e881bf0efc1d780de81d3059c80881ef084204aa044c66f0cd216d201cc00d09d200e44a940878c5625f201cc4ef001900c61e383b506810036018869501d21a5404380390062003c81a800d085e03e405e8c1f0112040468e40f99ffe40d433c80fd01f2068425990a908ae30fc349800481f33ffc81a8c25066e19e41bd90e902fe075c1b78f2b020203e474382d720721e9415583150602136c790848281fb0cdc1ba90e9030203e473c400d984a02fc07e83b51e9209f46129035043603f425783b5087a02fc3d283d7073a120c3488f490d663bf43548f9f066e19e4006811102e2146c1c0830b09c90446874879d06de0f7409b40fd817e037e8418238801b10f405f87a5095e1aa433c837506ee43a418084830d22045c83f800d07ae037c28d839c80731a54018803901d3186c1688ee31e9100e601882bb0022033c0188087089e40d401c85771d3213542a4854b01d202f423187491e4100e601882bb002200e4067c1671f7e404201cc0310d2a021c304844f066e1b240ed8e99056615242a580e904fa004c73c8038810f00c415d80110d2a150c2738031057600442e38fbf08b1012627384f88063021c19b80310c363b6c1464031810e003c024811102c60cdc2bb86790d2a033c0188f490d5a1acc0908387069e0d440eb830d015212b41f4830b078500c604381111ed60cdc07e81d300620602067c087001e012408881630d2a19e4190830d1ed63d2435686b3019e04fc0eb8054827f0cdc34885770cf20e0c17c835105fe04fa0b1c6910aee058c02b82f906a210fc01880e8827f187c61f84b3007104460248087066e003c34a813f1e921acc08881cf040e0e1a0e7c0870d2a003c024813f1e920774088c6ad066e15dc33c816303b6015c08882f906a230fc73e902d081e39e209fc049010e003c34885770cf21a540e781df027e081e0e9850c827f0cdc348871f027e0e1c355823b0302081c862423b983e00f43bd83cb072a0e4487d42079d7a3e3c19b8691030243a407d84c12182019473c909509760c241c8851f21de17620efc0870cf2003c02486910476073e75e833702c6076c02b8111205a0be48388f1b030200f43af4087810e186c19a87830519063e4b78ee51f4d021e00880870d2a08f434e896f1f4e150c12d87b50c4a0b0c3718c75095505e60998802810f139c043413789ae0c52043c953001e05e436480870d76044409b838682f3254c007832100921b2404386ad0d763dac802817907060be41a782ff001e30fc36486910aee19e40c78f9106b217620c7c4cf0ad905e60078321026f077c02a411785c20d4a06fc2db004619cc1f384e4819f1a44112825f04c6107c1378203039e138488340878d9201242bb84451d7a021c2db4049801e1a540248137066e033c30d8285051a01f4033834d076a420c45d860921ee42bc331835d21261502067c303026e1a540078049066e19e4304818f0d661aac7a48527019e0f1c33786710cc609bc08b849301f2037c80f4117878e0cdc33c80fd0b623b1c08b8179061e)) (q (ReplayFast.packedGroup 6 0x86c4e282c314750a1e10c8217004505f60c0817d01b2434213ec98510a2083c51d426f808600f414d41eb842607aa131c06300d2114212fc5f9216d096e36487aa847f0b0c16388888477029c80c401380260f3a11cc85b0a7221e211bd0691e2500e601c822f87822ffa112cd21007106ee124862b0375087e3dd8fb50511086e16382c51321081e3a98c8083fb21bc162887483df0ce418840d78712035c0f14003800638240018c271b5907a630d829a83c742bc0118219096102fe3499083017e008a0f0c61b04320f1c7a441df8c3615ec10b8444817702ec14b41dd8d5206520ebc3c10699072e25781ca839f0f040da41cb8d5219ec7cd8fe2838b164407c41ad8c32148a0d2c3b3078a420a0d0c62b1805063e84a8450831b0b54096860b1c75062e501853113dd060e1478529209904a65c38f8d17b61874041821302521632070c29f01c23c2a0bbc21302ed05ee2ae849c82ef08544c94175842a084c4374173866e0d4423440fb866e074c07d417189021312042c4610e3a1582022c085008905ae15088bb18c905a676d8051006e11520a8d09311760c5a0a4c625038904fe03f8ee081bf020c19c889d01be05f2083c04d0169024e0fe818080f3126403c404d8bd6013202ccf531cf101360178337027e013433d80932236020c30e805903b632640a884fb087604f202cc69d0f5e05ac083839f0f12323c017813f009a19ec049861d01060cdc741816902fe052402c837300ea082456e416981d605a20b5c13f005e024c34e87af0f1222740758107073e323c0b4cce702cf084c4db4107805e013409f809319be1df423684e9060e1294640807501323cba049c107009a3474026809309d23aca0b1c44908e504f60b1804e8127024c083c69d073e1ebc3c48c8f020d024e0268d1d01d61a743d7816701261ebc09e810682cf0cf404983570c4a041a0a8c1011f1104f6017813f066e18940b44093811a024a083c243145d037e06c9070809b00bc19b813f020e074c62981d70396037c30e808302a21a54286869d0f5e04f4167823f0772013209ec07504121e2462d8ce71de62c12083c02f027e037c041861d113a43a406c8337027a041a004cfd30012403c066413d827a2272083ca9b020e005414d41378816104466f40df82a20d7c0b380df0e7a04da0b3d059145d037e06f853102cd05a63d78789191e0e7c3da86e30f2e417432386490832120415d844d0d660e0a0b3d05914b9058e062807881f703ec7c44151805e076c09f8151010643a40b181a5194a076c04190e9034a187462b91190a36320402b82af0935058e0ed889d03363a620a8c35f0d3a1ebc1218a2f026e28ca09fc12100f903ce0108ef481a3087403e402f816a17ac017813f01a21a040a840d1827e03cc01780d10ae62b241cf86990f5e3b447f287a905be05465618535121904fe27380f381a203cc09f9037005e27c406880f3071a04fe29c815081e7034401788fd206e239a068c02f01a225f456682df1d0642fc27688d081a343e42d94093a0b2287a017cf37005e04fc19a87b501e618740c6402f9e6e1ebc768816301a2024c0178535140103460b1813f066a03cc30e8f370f5e3b44364853921f214bc0b3870902d2016406889ec82cf0e2c8798ab682c7242c10f8f36827f0d7c39e8a2f026f3cdc3d7878918b615cc3da86e30f2e18947df8f05209608340f18646826719f431285cc825702dc74941298902321a090c2091e1d045e2fb89f481ab03cc00680d51f51044604e833a81e743e422d82b681d323144b58c671579037e82c8a6a81bb08bc29b853911dd035606a84e7056d035687c800d09ce0dc204bc2df133101f6008800d00fa03747d080d5012d0376273807d01ba43e4273807d001a143a06ad0f907e1025e87c89e280fb01f4133835f001a3cdc3d78789012e035406f85330221037e79b87af0f1226cc7828b1a81ab3cdc3d68e730f6a1b8c58b85331752033e312868519c5025e06a8f370f5e1e2403e8335001a1b240ed809701be03a410980cf024103a675089b6819f1e2462d858f074613ec573409781aa076c3648f370f5e1e2403e833504ce0d7c04b80cf0a6e0442067c0cf1d4227b2067c21318b62c1204bc0d503b61b2403e8335001a033c29b809681bf3a8459040d581be03540068fa881bf3cdc3d7878900fa099c1af800d01d2037c08b854501e6044608881218426316c57b4117895e13ec099858102f1044679b87ad1ce61ed4371867d13be1fb43f588131f7e3bbc312863a81e73cdc3da86e30f5e1e5c33e90f903d200962b98025159103a600684fd01bf0dc487c82b6804b189401240cf9d422ea204bcea1179501f603e8097019e000482c90f9132d033e04b807d0002033c39e8a2509ce000439e80df0a66263a06fc0011e6e1ebc3c482130316163c0758fd681ab43e412d40cf80fa000404b873d21f203ca04bc00d09ba003427384d0811318ac63a407d802201f40068089012e03540674097801a01f487c8089812e037c79b87af1da203a40448a4e81d33cdc3d78ed10a663ef47bc8abc81bb0f7c4f8407d81ba003427380e913e2265c50589e3134e0e9c03e80fd98d2334a074c0e90e7a03ce4c48537131503a64ee853713d1037627380dc81bf2b1c32a8a7081bb037400680df0426416450f8a5314ba) (ReplayFast.packedGroup 6 0x2fd41c78b78813344a419b82e70c9e08c4300801d960a14c458d4015801208542d388230ae21e1c3c786d7002a036c00e81c3082e205200ec0091fbe0b7c7c182eb098626ba00ac00906463dec0e14009819600245ee801522520364051801d01e60cc2004d12901ce005406c80a30c3a0074065815b0012197435886570cb6026419080af190201d405288bb03ee088409f80b907fa153c2ee8d4a8173196c88240af8106187419b82d1059e0dd42e58a9b02a602bc213912a8133020c30e833702e602642a690c681333cd41bf400982b644a407380150d52036405180830c3a007419b80b9018e002433786710cc60584755815119020b3c1bd8373015e05541be81af1edd002606c854d2252005405180d90c3a020c07386a9066e02e4063815b001200740658099085212d434982ad21360584863813f190222ec88283fd0a9e0b92063c32106ee0de40f7409982b6039c05180d9002a44a404c86650ce612f4063807501ae431a063c0d9014644a43be86a9002a288c0fb80d7218e320204cc77d019a056c354851f20da431c349840f190201d410284df008602641d580c681cf032c00a80e7009a08a2073c01522520364051801d01c7167c58040db8d8e181c66840cb814644a406c801503ba007419881830bde04a200ac0d9002a08a407380150146036c06581210196036c07190f90d69038e89480750576038a073c01501ce08a2079d0f90305039e05180db01cb43e44d940dba252003c58b853101b5038e74280df8ab621a2065d12900222e3c0078bf1002217bc0c540c7897641e40114015814644a41f580d902b6020c063800f1d2e03cc00a80230086187419c837d027e03240bd81a702a6142c0f34015a2520364007815b018e3a5c0798209019619dc00a81f703f607e464082bb01be153c84d863f036212dc2f786f481bf19dc1b140c78d5219dc30e8339018d032e89480d90d5219dc30e833901be031e063819300ea172c11d8fc120a2032c28e868b02c1037e06f82090b0e2c7c14089b281bf14c4584853101b6161c4d782130501036e894800f1601036606c858515e10366298824681af0ab48944009814a0aac00440a580ea0e84640407f80fe0f1422940a3944e14c4515408b878a426a03dc6190d1a19dc35485fd0aee06948064065841e0b043d086f704a5016646e80ed10f1007e3348ec30c36007c26683b71db61abc028882901320ca4144401f8c360164032859904f2007a032c6af0cda19a4330866b0c360b641db829880b319a476186af001e186c02c828b01161de412b40598c36166400f807b0ed900860598726803f0dac22a400f8cf20ce4041801d003e22742e580d900423a2400781ad212e424405180a5094e09941034021803e227419c85cb01b2019400e808300420164355801f113a0ce42e580d900ca020c33c80d7050e0ecc17d877d195a3ad454640d7803e227419c85cb01b2007403a80d700ea0a9419c801f0b960164355801d0cf2179c86540598d56007c44e83390b96036403286790cca199c3318ec300b212c4071869f076e34e430440af819a02bc28f40d79f8239e202cc059003e227419c85cb01b20194041828707660bec3be8eb51cf1016600f889d0672172c06c8065003a020c010c19319020a1c7e082fb1cf1007e00e80830672186c00f81c900423a9c66f845104c60ecc06b817f018e085c143815500b23d0405386ef1901035e00f861b0042337c1d9826301ea036a010c01f03aa30dc00e802101ae008400f81d5186e42bc0f1801f0042037c0e4801d01060ce430d867901ea05fc073815501ca0a6c10f83fb085601b42cb82d30d4219d206fc02101be007c0ea8c37003a020c19c861b0cf2078c07a817f02aa0fec1db8f130bbe029c64083290c61037e00e801f03aa30dc01080d7818e020c19c8599050e42ac1fd4021803e07440ea80830c360e241d980de803f035c07d8021003e005c2b386d081f7035c04183390c3619e407d84950ad63e9484740fb8106186c22880d704c603ec05386790672007411d8c81065215a416940fb83b2073419c861b0cf21e4405c856520ca0a1c89540df826e05ea06bc01d20d203ec041867901ae1b2c744819d2086129c1c48137046d035e00e906901f6037c1c480d681f7033406482f281af30dc06d801d20d210cc82180d681bf00743018f130416031a06dc01d050e031a06bc01d01060ce433c8155097a41940bf847d033e036c3458cdf052619d42cb807480b3016417d8122803b007406b859906d6337a04aceb51db1007606b80950cf2020c19c861b032601d40eb801d113a172c06c80df01f61e9422283b7076610ec0118223032a080c30483631cf2136475a845081bf0ce404180df03be07a200ec3390c3619e40e983730cd61984334866d070a424416c801d20e205fa06bc0950106186c85780d7088d025603480950142315c17940d787120ce40f180d7113a03642e540d781ae2c9a179c0cd0efa0edc25240d783a6035a12ec2c31fbe083c12e42e58bba399216cc679088a1ab433a417782ee32440f542b581820ad216bc21d0566330a065c27701961142159cfc91412083c53742af8d2a17a400642a18022192a14fc2091fce3f52127c20900f908ae2f282c30456093c7ef429780021cf2140c2c705010a3e0088fbe8437)))) (q (q (q (ReplayFast.packedGroup 6 0x5c04e867b000612b406c8be70af615e430d84eb03c2001405f913502bd001633d8693000612b400b80d9000a04745f3857b0af213ac30481e1017e05442048c4d1096037c06d401789da13a43348072800713a4001809d007a13b42de400380060b8c1708023002d00f6276800309ce05e402240238c3a42ec01f84ed1a3a008c08183990ef9005e2768003002e0b8c1708671095a187485d803f1a3a008c081839d054610a4061400385c60b8401e800300c6008c1d684ed1975000e27382e105c600f484a8017013a12b427484eb099606040e3800300821ff41d88c3d2105010617082e3007a42543388693002e027426581810a4a0112001c29b0c3a05dc06a8002807b005c17182e10ce202742568ebb09ce00fc0208043077a00f413784eb02ee060422f80d5038e000e24480031f6d005e08a803705c2045400b803f813a12b430e8081030a00fc14d4017822a139c00b84ad083a04040848044822b13a451040c385c6045408f8e78809f32ec061804e827f0efc1d790830cf20f942ff8577027e0b6a0bfcc43188a1af209cc105210a04e40be40fd81fa3dea0bdd0850e5a0a320bbc449093905d621690e082e726ac1618a3482c3054c0b084f1011105860a9855301c1054e0a988990a66022427385371135054e0a988a11152229c452801101c602240b08d1b07b6228c20c8d1482c3229445388a901c600440b0889b0fa21f3c44b80a51fc23b947df848f090a065c14a852b0571058645388a909ce022407188a482a7054c453415b80021a620a9d0f910e500860088f370c4a0a3c3da853506ae34dc14a853b0dc6008432340b9858e0a3a02cc0f100b101ee03d887d1106221433e8ecd0f5e1e243cb815310f208e429b88771102004478784ff0171054e44188851d9a1ed437187af0f1201ec43e84e9135617c478780b91102322443b861d029101ee0a984e710f201ec29b887680f722040ad888302a622147a1828f1cee08e415d833d001e015c03d415b89e2054e00484eb1106002443d815b0412054c299887682a7220c00481610f5e3b440a94171841203ac690800c82c31a6c34e8681000221c20adc00d02ab08bc18984e90c11054e74f83c109d2347a04ac6a9012905462bb8200827f15fc1d4412b836a082407f40e38022038a094c00f001903ee79b87b50dc618ac1ab87c701e63e4c29a80fa804302dc22e80208247000479b40fb832e117414a812a81eb000434e40e585860b144e5407b847e07f2003c07b000d028e161820f09ea3faa044c00909d2002407284eb163a022410481cf0019022605184eb163a2b8c4d985fb01ea2c6433f86970f5e3b4404482ed01d6039448c803b0a762bc2044c0e5001e2bc42758b1d15c626cc2fd80f5163219fc34b87b50dc6022458f40a389d62c7457189b301ea2c6451582c30bf619fc34b80a30f6903d62758b1d15c626cc2fd869d0f5e3b442758b1d15c626cc2fd869d0f5e1bcc2758b1d01ca15dc073820901ea1a4407d82e705ba10fc88e40fb89d62c74072857701ce082407a869115c626cc2fd82e705ba10fc585852d15e218641e0800f14560b0c0b88e8481eb13ac58e8ae3136617ec0728a830d021a5c3d78ed101f62c642bb80f501cd03ee27580fa82430b1c12f40fb81f626ca072c0e1163a039458b40fb963a173c54140f584123de2079c62b0bc23fa2073c7c30019038e33e86970f5a39cc3da86e3019d00b6275802c81c313ac00440df813e028431e40db8a26155a06cc6791ecd035e8768981042a268a066c41b1416083c53840b982ea02e2065c2b31c790056312861d0029031e17883c10fde03e2057ccbb02f902963128bb48133026405280af1e1e02bc04c80a504fa031c16280cb1f7a1a743d784ef09ce1e240bb90f48197154c13e80c7058a02bc052808b0c1607ac245853121ea13b419981751cc206f411b8e1e818f02640528e8504fa0b5406380df1f79031e27784f30c160ccc72940b99116083c43e40af8436029416a80af066607d472940af8436029416a81471ca613dc30540a5802202662e4821d05660b540c68e390666141c16a821d0b920acc71c8333031a1404004408b89d2002203fc4ef001101ee3158625141900b62788008803b314462786bc802b15cc041858d09020382004c009005a0b7c00a8feb0131005601680150b0e007439d8e73203a08c2016c1c307d608c401685db0012005404c8587003a0b0431280650c9100b60048267002a0b5404c8231003a002400a80d90b0e0b040ad828f0c4a08a410880e300f618d401680a4802b036404c807f0172005203fc0c7015e346c2bb912907d619e40ad83370012099c0458edf00fe109c84d8ea71e260df203fc00904ce44a476f85770c3219e40ad807f2135022e1f580af0aee346c30c8679018e056c00a8445055e022a063c0150022070c00480151f76083c04c40af815e026205cd0f901c502be2a78015001217dc5509024802b0fac3549129066e005433c82290d8e0b4c06c401581c644a419b83eb0d52005440c8228802b00542f78098814b2c0c2988b18813326cc29889ae802b08a400486b3042a005404c801d18b61e3c36b80a51ef206c2052d0370385028e39482528133002410a832304861e7c04c87410d7e316c2c780a317a22f141c789ed19422dc2051c531074a) (ReplayFast.packedGroup 6 0x4e40bf406980e2001c33c865b0cee1f5c0348fff206a09648ad82ab220901a6034807f8cf601fa034c06900e20b4433c86770c1604b468b832f010e13cc2528d4509121adc0b44087800e196c32b80b280d301c400386790cee0134043807d014201a43058d1701560cba059c3e908ca175a055c67b015313cc0044069815201c4043807d009a19dc27b832f026e01a2054c00700e20134043807d014219dc7ca8d16814319e433b812d0142435427b8193065e01a2043c071000e08243628087014319e432d86770bb6205c0964087809a19e47dd8a8480e30284038808704761adc35c815f1f820aa48ad40a180e219dc1958d07013f02d465b40879f8219dc1958679043a32c413e80d706b603341a18d0680e3195c32f86771a920aa4153831c800f19e433b8605000d01a633c86b90d6219ec35b88b7020a05fa033c6790cee0b5a003c6770cf2177400386770c6a0bf46a540298cf60022003c679002218d46a5802904ea330c03380690426001a034c6230341019e00886351a9619e4033854717f9019e00882751986095433d86351a960c9c15d86b7020e03d43d787890f2e01c464791110ec60e7c043841904ee114a014c67b002218d46a5832700ce0aec33c8cef005201a45fe8c071fb619f44038a73090214dc29c8baf12f2064c1268cde80d319e42a3867b064e004408380f50f5e1e24888808700d20044306810701ea1ebc3c4858b0412323c1cf87970d1205947a74087851e2ec2034c539080900a6311801119de19e40d081070ae203d43d787890a6e14e4043809f005202842a68068814318ac5d9409f820e03d43d78789002241641778cef054e336462a81f0805302a401480bd185d021e29c8087055a01a2014c29d015202ac0148c8280d314ac3158bea80cf19ec0338069013e02843f48c3519de34f431c8d4b0c1e211c295884c80c70acc61c403b80760384278803b95d208d4575806315d200ec0088f370f5e3b44059800d04120b9c32889ab016e1b2419b81db1d422b9a05bc0111e6e1ed437187af0f2e2b9c3128ffd0172184421c8b328167018c574803b0cf2186400780b3016e0044364833703b601247508b76816f26ac0088f3702e60a3c5228127166d02ce273803a80c72ba401d8063016624f429c84e716e102ce0088f370f6a1b8c2a98fbf0c4a39dc69b82951ffa117405b80f90fba02cc3b8849109ce158a07cc0210a72139c41a406395d200442ac893f0a7214bc5b98b15078204aa01dc03b001200c4574801100c62b9400480fb0076000c122403b80c62b940048ae9029e03d43d78ed101f208f409f803b01d6043417640f98012004414880f902a314a404440f98fde0f0407c87c3041203fc570414f80c62b940048ae9002229ec07dcfbb02e20232031cae900c6041c07a87ad1ce61ed4371858302ca004452280fb019e290a031c063020d04fe1358a42821b083c4d5406198f601840868d8a81970874065412984f601f2025c04b065d016e2578edf0382016c0ac8156807300e40e280e68203065c0804123836e0d8a06dc0b708ba036a080c1010695047e47c853914b5047600f9134822b06447b5844482130864761800c820704fc63e41018296036a07dcae502ca291a07bc6c9000203dc07284e703b60cdc12540f7962a14b457d40e58b3a3fec1b04045808a03ea010c045004102ce02280b281bf011415c40db808a3eaa06cc6451a21030e0728a41058e265a05fcbb70a722582051cbe121f227da04ec5391779026e11280f7192902062fc80a280e700347fb809b01cd018663d81ed04da38e202fcab913f208ac531405b9dbe07040ba404f810642c2022c04f008a0044410805b0f29013e41080450022013c02dc7b10f31013e022804f06be02d4030805b00be01cc42c86170c9a19443fb815b0f5e1ee43798ed10db609c440082e9199e0b9c0b6820902521f8a031c0030011013e0228063009e1a0433e880c809f0114027869a80c7011407a804f902202043d78063013a0114026885700c61ebc04e804f226a214c29980bf0a6a1f8205fc00f1081027619a8045009a1e5c030805f0c2a216404e86c910aa14cc421800f0a6a1f8a04ec04f18dd018e3d788210f2e017c03086151da220043fb8fdf1019013e031804e8103020441040958a660222040c82b00e70114030805f0f26048a031c06100b6017c354881f00e630740318c2880e7207c84886a9010601cc849826500da029c2174073903e108c030805f18ba33a4386842519d9018e7a08094809f3a9440f4045808a13c4413404581c2209a021c695013101061a78364807f13a4273849c807b13b42748c94806313a427686e880470a0c142400389d2000c00bc4ed0321000e27684e9004600140018c95095a19ec00b86ad0c3a0b3420e80370799005e2758c9509ce347c04e801719760a3200bccbb095a005c01184e7000a1a4c33d83f9054a432c1fc82a50cd21aa41c288bb02d641843998eb708ce1142011cc95013a12b4011861d030a013a011cc95000a000c34984ad0cf6008c04e84ad0d5a107401b804e80472f9c1cb841c802f0014275860a800b005c27484ed0046186c04e814f000a0474018803c800b027430d8003002e2f9c2768023000a15ec25680d90d2631bc0d1836d063d00f62758f48804713a40c8400589d2)) (q (ReplayFast.packedGroup 6 0x4474186990f5e3b4405a800d0a72242c4728fdf023e009608e8008803b02d400e8025006601340138ac7119a101c5e74027809a22840268b010cfa03c40134033809a139c008869d0f6a1eb43718b251ce600440268089019e2c82013c011009a33ec6848f5714322b143288132804b13b4054401d804a013400e803b004e00d476680330f5e3b440744035958e25dc08588cc8067013476687b50dc614d42fa848b1ffa25d2012c01d004a009e276801d0011009634a80310a19007600e8011004a009c0ed86c9066a00cc075818100ee04a402b833d07c233fc29e84a10ad900ce00e8011004a3cdc3d78ed1004e0134542824f1e51009e00381db0d920cd430e804f1d12020c151861308f64244110829a804b0134592401d800e007419a80250c3a184c297800a804b013400880d504123eec2dd401d809a246a00ac11520620052005c02d0015005635d80ae80170054589800b016a004407a87b50e52009c012800f001a082400e8b5113ee00be1638252803b2c5401380251626005405a80f50f5a39cc3da86e305de004433e8fbf19c6204c7fe801d052a065c418834b0296036a012cb13014600545898b1515a600447df80b9059627d4013800b1626004458a8fbf057619f400a80b501ea1eb473988130f6a1b8c7fe848119c614f4069819708ba099c3d787971e1e083401281a9106e3052014c46b01bd00764d882c7162603d4005800f001a08243da87290002094a00acb13003a013458a8029002a0a5c4c640159626007458a800b13ee013407a87af0f12000462d8015049d00a6589801d009a03d43d787891e0a2c4200ecb0d003a009e5898b15162226c47fd8a28803b2c4c58a80110c36002c00e8007066e1b240ed82231d42445a00ec00b001e0254577400b801613cc88f400b80160582009c5830085002e88f801d007613ec005802f003a009c88f803b002625841ed8d1b0832258c7478964802710d40178013004e007458a803b0a7200a47e68aa7108a346c0008045177100be00e803b09d2009c0178b15052e00cc47980f50f6a1b8c3d7800112a2361430e814912c900ce013801d162a00ec29c80ed0be613a44f24013802624ac418801d162a009c0108b50804f007401d911f0a0a259c00e803b09d2027200ec02722420072014c539176d007600e83ed223e154c4b3814d0d361ebc3bb8027025e25447ab8fa30412002c32984c7073e0e940da8960804f139c88f401d89e2447a009c01302260222009c013005a00740008b150aa6022c01d848b014a3f4200ec22d09ce3f1a009c013007613a40134013802600b400e8be3157217b42698be8804f004c016822c803b00b40098ab905be259c00e8a6313f2017c12e8b2900de2e6c68d80810075007601680130b8a00b4009811d1f8d006600880fa8027245c00984e7002203ec48285351561004e0178ab3022e258405f808d01da13b4460400b9b0a2e1429d8950800f19e433b800700fe182a003c00b082600a40038029080602ca005c00b005219e435c86b10cee19ec35b81351976136c7c580191a9634cc0c88013033600dc00e81810375002e00580290cf219dc01380a11f1600cc2ee8029000f001c02e4033818a157c3ac402789aa002e0058769028e002c20980270016031420a836b00aa3b6c0288033028e1adc00386b9051a19e43588cb102fe30840a18c9703021d6a005c6790cee00d40fa80290cb6195c35886770cf6012c697806307ce1754005850d206215b2031c029000e19e433b801900bb352c68186431a89012e01486790cee100c6998f8b0bb900d61e98d2e80531adc35c80290cf2087401a878503ee02ac0874029809600a405b80070cf21ae433b86b7028e104c2068417210a0a3422a80670566305c034404b816e051c0258029016e001c33c86b90cee19ec35b8191197602bc1468199017a018a025c2b5016d00a605b80290282030400386790d7219dc35b804b02f6421402e833301a2104c22a404b816e0ad4014c67b0c4200a429e80c9009634dc05580870491012e0668029016e001c35c86b10cee1fa4000804b0e2e4432066c0290a7a188433c803b019a1b9c1f140cd819200a429e80b70c4234dc0a386b90cf602bc12440c9816e19e435c86b10cee1adc064803b019a04ec2fa860b0039033635c867b0d6e064405785a501a9032605b867b0826051c20b80c9010e0412064c0070d621adc35c80c8810f1ae433d8086819331046258645003902f633d813b020900a601480b70d6244e42b640b78cf219ec05b8d11017a00ec06483f507e6342c0a28d0c81933f3c05ec0bd082e345a05ec00719ea036405bc4130cf219dc30580278cee19e401340b38cf2196c32b86770ba6177201bc6770cf6159c01b81310a1900de064853f0ace12942378d2e8037141c0044013807619e433d86b71a8a0fbc69583c90026006c01b818e810f42140be40719662189459640698cf219dc319400780d201c408d8087000e196c32b84db1cf6175a038c08700d201c400386570cbe0c6c1b49106810f021c050c6790cee07d2043c069044e01c415d8677010e0dd419083050142329c63680b3114e21cc07a87b50e520942059c6b90d621adc092874d0039028633b867900fe04b2043c0690cf21ae435886770cf61adc68b8001025a174427b88a701e2) (ReplayFast.packedGroup 6 0x407a87af0de6004c15d80c300ae3a6423b804080270094107827280230064002400d89ce00740038001002200343d780f50d321a040c4400d8de63b44491853914ba0b0c0154007800e0014001811d016a004c00e800f0b5e06fa003c0050006047405a801f0026007400786190aee0424025811102be001c0df4005803a000c01086a90046003489a8027002a001422c402780060084354800d226a008c07a87b50dc600740008afb09de00ec090848716c203bc5af402594ee02b453a400d803a008c001800d04122bec0138025018603d43d786f30f6a1b8c22082a0804f00745194025804603d43d78ed10042000c0068209003a00047f582ed05ba1b2427984e7008a09242ca8048804300740058021016a017c0ff40218006008400e800517390086005801d004600842968a52804713bc01340218002007407a800b002214b409380f716810076012801d0042008a015c20f05da05bc139402380060004006802300b603940f240238046037200ec003003a047430d8335009e00941b08003004a186c00e811d00223cdc19a804f00161b241478ea1057602ec12a8510803b000c0128001016a00bc25f85390a5600ac48f800b003a02e423f85770fb60424021402f804a000401784e708e900be05c84e715a100760178539003a0b1c05c80f312f100be0088ad1064e06ca015c5c7017210c2012c00300020084277803b00be00440128f370f6a1b8c05c8233159d0096006820900222b6479b87b50e5200ba011cffb0b8d0086277801989e6006200ec933084224c200cc0030c32169200bc003002613a400b869303960064012401389d2001400b4003803a00e4009800311ee00044bb8ffb12e9007600e80130a6a008c00e80030002004c27380208047139c5f9402197de3fec533401d8002000c00e80010072000c00984e30a7225d47fd88f6803b004c52c8bcf1ff62f2a001c01d0072000c00984e2803b00e4009801d0b72000e0018062803b00840088f370f5a39cc3da86e30cfa000400984ef00760074177881d19c60a3c40980b900560b2415e81008043038c008803900260004427804712d60cd4011801d07da0082011cf370f5a39cc000828f002610845f682bb0f5e1e5c348852f0a76002c5cf80090d5218741ea84af04aa008a01cc013164200e4026805f00260164044404d8072017c033403980262c9401c8000808f004c5f780b916a900e60098b2101722b5a01bc0030131009634a815501a90066039800d0626313401c4001802626d400086410002154c004801904fe000200cc6950c3213a41e08047018e0a7c67840018112139c00088d70a7226ba000c013136a022400c8001004a0cdc364803700161aa4024825b00fa08242cd80ff214100de0ed86c9066e000429580371d42139c4f8403789ce27b2012c025001e00dc01283390112186c007800d02be006434a80150c361f042a48781050e418c78f40158c360ce40af86a90aee040c27384f3002900de005852d135900964c189bb13520b1414789b6803302d401b801901120cdc34a86c903b60d2419780970a0e009200cc077009a025c012801909d20152012c03b004a17d410482e71f761b5c68989a680ab346c2838ff500220154684404d80261a540344037816a1a54026807700fe007403d80370a0e13a4082832f00aa311203fc3350c360474027859c809b02d4009805f009901ee00985be80d301a400e401980f60c9400c82b680f7236c4ce80190a72275a03bc013009b01344fe4069934613ec28389e9080e01ea026c9a100320022009c04d0025006e02f80088027004c87c90a08027041c009800300d2041c07a87af002600043c4801b00763df43da86e30c3a05245844069820e00040b38f0e809b004c0018106803713a400d801309d2013408380f50f5e1e5c3c480010d2a054c034867d09fe01dc67380f1160901de08380f50f5e1e5c0008013009a1e24034867d09fe059a034c10701ea1ebc009804d0d2a054c27487970f12000458480f106aa13fc597404d89d2168c08380f50f6a1b8c3d78001002618740a484748027004c02680f50f5a39cc3d787970f120004177835f00d201dc2b98c5b083619f43128eef0352204c82e853d032e07cc20c85a10952145c037407780d243e44c9406f8a3e002a034c013009a000407a82430f5d019e004806389d2007202fc4ef09e6017619b85bc80b303d43d68e730f6a1b8c00880cf164900de30e803680ab016489e4007800e048a011c0070045014600381628093001c024404f800e184a025c00720e90116003840e8087001c84d4037800e326201ac00706e500ce1978348804f13cc0c88024802f005c012c01d001a009401380e7045e1fbc0e24027803a00940048007016a0cdc00686190446076c309866b0cc219a4336800b05b210ec0b1852b01223a64036808f09aa3c740d5832701621762012c01d001a0094189809a804b00740068027004a00cc05a85390012062446a811d1ff623a2019c01d004a009c004800d00221a743d78ed1016a047429c88d703723fec4754025935e00740068027016a00945578ffb001204745094025803a004400680270d021a643d78ed1016a00cc01282f6806700347fd8009023a289a013c0b5001a004474186990f5e3b440138aad13da3f7c0128a5a804f))) (q (q (ReplayFast.packedGroup 4 0xa011c7510009007e109800480331794002401789d600e4274812d09d6006401c821d09d6005c00cc031000d005e27584e9003e00cc01c8023003200042568017073e1074075803518d500660178018804713f43058022802f00bc00b40358ae6000a00fc4eb000e00f401d84eb007213a401984ad006213b401f8041006e007c225844300863c4c29f80a707c201bc130806d04d200d41bc852900c20062021c337012500de02084ed095a3d4401b40418892066c68e403f89d600e40188098807b00fc01dc4ed09d600cc197803b1cc1005e00b8018807713ac36a8039807a13b42568367083900de274813c806713ac27684e900a600cc25683c70f4e001a019c4eb006e001c27484ed00b9008e1978022805f122c01d402b8bf200ea00fc1db00a1001e00f800b0a72001a00fc4e7003d005e07e8016804f0b7c006400180022c8a012c00100e1008e00080ca80430004594401f80020ffa00ec00115b500660008a68802f0004560401580022cc2009c00115f100460008a30801b0004545400b80022c1a004c0011049001e0008920800b00044dc4003965a00060018017001600040a840038012000600680070d2a004400080b50d920cdc0ed85070065000600180050c3200441db811900d642ec0068079092e057468d8007003a) (ReplayFast.packedGroup 2 0x15d400685ad0f3e1e84032852b0f2e1be41208f75191a0214158400d80320082000c00f0002002c00e800d003e1e7c00280252081007e3c48ed107a10036007801f00010026005801d001a0024013809f002a14ac29885370026008c008802f05760afc165807504121cfc63c82f51d8a061c014402f8f92)) (q (ReplayFast.packedGroup 1 0x5c003801b000e0004005853700250006005801d0012000400880250006026468d800d00560012006d01500ca0012001c003003a005421a82ef0042) (ReplayFast.packedGroup 0 0x5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28307 : (runProg 6 (evenMask 217) (s28307,get4 s28307 0) p28307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h46 h56 h64 h68 h84 h90 h93 h107 h108 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s28307 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4251 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5174 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1852 108),(R Z5856 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2700,Z7285,Z2700,Z2700⟩⟩,⟨⟨Z292,(R (R Z4764 u84 84) u117 117),Z292,Z292⟩,⟨Z1121,(R (R Z5423 u29 29) u93 93),Z1121,Z1121⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,(R u57 Z3022 57)⟩,⟨⟨Z484,Z4955,Z484,Z484⟩,⟨Z1373,(R (R Z5545 u29 29) u93 93),Z1373,Z1373⟩,⟨(R u108 Z2283 108),Z6524,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3425⟩,⟨⟨(R Z704 u110 110),(R Z5058 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1655,Z5696,Z1655,Z1655⟩,⟨(R Z2556 u117 117),Z6957,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5222 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨Z2825,Z7453,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4820 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5459,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z6328,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u108 Z3103 108)⟩,⟨⟨(R Z540 u67 67),(R (R Z4977 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1426,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1426,Z1426⟩,⟨(R Z2344 u110 110),Z6584,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5733,Z1723,Z1723⟩,⟨Z2610,Z7021,Z2610,Z2610⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4539 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5246 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u46 Z1939 46),Z6126,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u56 Z2885 56),Z7559,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4877,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1193,Z5492,Z1193,Z1193⟩,⟨(R u46 Z2141 46),Z6392,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u68 Z589 68),Z5002,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1559,(R Z5607 u127 127),Z1559,Z1559⟩,⟨Z2415,Z6672,Z2415,Z2415⟩,Z3568⟩,⟨⟨Z779,(R Z5117 u84 84),Z779,Z779⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2647,Z7117,Z2647,Z2647⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5288 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6196 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z7761 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4914 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5524 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),(R Z6456 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3333⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨Z1614,(R (R Z5649 u117 117) u127 127),Z1614,Z1614⟩,⟨(R u108 Z2487 108),Z6893,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3647⟩,⟨⟨Z805,(R Z5146 u84 84),Z805,Z805⟩,⟨(R u107 Z1796 107),(R Z5824 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2671 56),Z7191,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4353 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨(R u68 Z1857 68),(R Z5868 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7302,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z296,Z4771,Z296,Z296⟩,⟨Z1126,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1126,Z1126⟩,⟨(R u56 Z2044 56),Z6284,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z492 u90 90),Z4960,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1378,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1378,Z1378⟩,⟨(R u108 Z2287 108),(R Z6536 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3437⟩,⟨⟨(R u7 Z713 7),(R Z5062 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6981,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4416 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R (R Z5227 u29 29) u93 93),Z924,Z924⟩,⟨Z1902,Z6080,Z1902,Z1902⟩,⟨(R u56 Z2829 56),Z7466,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1163 71),Z5466,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6348,Z2083,Z2083⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z573,Z4981,Z573,Z573⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5579 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6608,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3512⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z5739 u117 117),Z1735,Z1735⟩,⟨Z2619,Z7042,Z2619,Z2619⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4624,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z5258,Z974,Z974⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7633 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4888 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1201 56),(R Z5499 u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,(R u126 Z3306 126)⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨Z1572,Z5612,Z1572,Z1572⟩,⟨(R u107 Z2428 107),Z6708,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3610⟩,⟨⟨Z785,(R Z5125 u84 84),Z785,Z785⟩,⟨Z1759,(R Z5773 u127 127),Z1759,Z1759⟩,⟨Z2655,(R Z7129 u28 28),Z2655,Z2655⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4747 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6216,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z7848,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4922,Z436,Z436⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5530 u29 29) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6472,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3372⟩,⟨⟨(R u46 Z659 46),(R Z5035 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1637,Z5657,Z1637,Z1637⟩,⟨(R u108 Z2499 108),Z6898,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3663⟩,⟨⟨Z810,(R Z5151 u84 84),Z810,Z810⟩,⟨(R u107 Z1808 107),(R Z5833 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2675,Z7227,Z2675,Z2675⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4371 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R (R Z5189 u84 84) u117 117) u127 127),Z877,Z877⟩,⟨(R u108 Z1861 108),Z6036,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7423,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4800,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5442 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6300,Z2052,Z2052⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z517 u43 43),(R (R Z4967 u29 29) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1386,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1386,Z1386⟩,⟨(R u46 Z2297 46),(R Z6550 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3446⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5716 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z6991,Z2589,Z2589⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4437,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R (R Z5233 u29 29) u93 93),Z940,Z940⟩,⟨(R Z1922 u117 117),Z6100,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,Z7482,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4837 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5481,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z6362 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u108 Z579 108),Z4986,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1445 u84 84),(R (R (R Z5586 u29 29) u93 93) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6644,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3528⟩,⟨⟨Z764,(R (R (R Z5107 u29 29) u84 84) u93 93),Z764,Z764⟩,⟨Z1743,(R Z5746 u127 127),Z1743,Z1743⟩,⟨Z2634,Z7074,Z2634,Z2634⟩,Z3860⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4656,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z5264 u117 117),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z1974 u110 110),Z6164,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),(R Z7692 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4900 u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5511 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6424,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3320⟩,⟨⟨(R Z625 u29 29),Z5013,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1585,(R Z5628 u117 117),Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z6885,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3616⟩,⟨⟨Z795,(R Z5132 u84 84),Z795,Z795⟩,⟨Z1764,(R Z5779 u117 117),Z1764,Z1764⟩,⟨Z2659,Z7145,Z2659,Z2659⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨Z268,(R Z4753 u84 84),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5302 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6232,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u26 Z456 26),Z4927,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1358,(R (R Z5535 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6488,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3382⟩,⟨⟨Z679,Z5040,Z679,Z679⟩,⟨Z1643,(R Z5668 u117 117),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6915,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),(R (R Z5156 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z5841,Z1821,Z1821⟩,⟨Z2680,Z7247,Z2680,Z2680⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4393 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5216,Z909,Z909⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7443,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4815 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z6312 u28 28),Z2069,Z2069⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u107 Z523 107),(R (R Z4972 u29 29) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1390,(R (R Z5567 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2310,(R Z6568 u28 28),Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5728 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z6999 u28 28),Z2602,Z2602⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z5240,Z958,Z958⟩,⟨(R u46 Z1926 46),Z6114,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7512 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4863,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1177,Z5486,Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6376,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u68 Z583 68),Z4992,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u126 Z1546 126),Z5598,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6656,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3547⟩,⟨⟨Z775,(R (R (R Z5113 u29 29) u84 84) u93 93),Z775,Z775⟩,⟨Z1751,Z5763,Z1751,Z1751⟩,⟨Z2643,Z7080,Z2643,Z2643⟩,Z3864⟩⟩,⟨⟨⟨Z194,(R Z4691 u127 127),Z194,Z194⟩,⟨(R Z1044 u29 29),Z5271,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z6180,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R Z7746 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4908 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6442,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3324⟩,⟨⟨(R Z646 u93 93),(R Z5017 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5636,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2463,Z6889,Z2463,Z2463⟩,Z3633⟩,⟨⟨Z799,(R Z5140 u84 84),Z799,Z799⟩,⟨(R Z1789 u43 43),Z5817,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,Z7166,Z2665,Z2665⟩,Z4069⟩⟩,⟨⟨⟨Z288,(R Z4758 u84 84),Z288,Z288⟩,⟨Z1108,(R (R Z5418 u29 29) u93 93),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6248,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z473,(R Z4933 u117 117),Z473,Z473⟩,⟨Z1368,(R (R Z5540 u29 29) u93 93),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6500,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3388⟩,⟨⟨(R Z700 u110 110),(R Z5047 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1651,(R Z5689 u117 117),Z1651,Z1651⟩,⟨(R u121 Z2541 121),Z6941,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u65 Z845 65),(R Z5170 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R (R Z5849 u117 117) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2685 56),(R Z7255 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4313 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5176 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z5859 u117 117) u127 127),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2706,Z7286,Z2706,Z2706⟩⟩,⟨⟨Z293,(R Z4766 u84 84),Z293,Z293⟩,⟨Z1123,(R (R Z5424 u29 29) u93 93),Z1123,Z1123⟩,⟨Z2031,Z6268,Z2031,Z2031⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z487 u90 90),Z4956,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1374,(R (R Z5546 u29 29) u93 93),Z1374,Z1374⟩,⟨(R u108 Z2284 108),Z6526,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3427⟩,⟨⟨Z705,(R (R (R Z5059 u29 29) u84 84) u93 93),Z705,Z705⟩,⟨Z1656,Z5700,Z1656,Z1656⟩,⟨Z2560,Z6971,Z2560,Z2560⟩,Z3762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z915 u90 90),(R (R Z5223 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1895,(R Z6064 u28 28),Z1895,Z1895⟩,⟨(R u56 Z2826 56),Z7454,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4821 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5460 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),Z6332,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u108 Z3116 108)⟩,⟨⟨Z546,(R (R (R Z4978 u29 29) u93 93) u127 127),Z546,Z546⟩,⟨Z1427,(R (R Z5575 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2345 u110 110),Z6592,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5734 u117 117),Z1724,Z1724⟩,⟨Z2611,Z7029,Z2611,Z2611⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4551 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5251,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1951,(R Z6130 u28 28),Z1951,Z1951⟩,⟨(R u56 Z2888 56),(R Z7590 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4882 u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u56 Z1195 56),(R Z5493 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u46 Z2143 46),Z6394,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z5004,(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1560,Z5609,Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z6680,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3570⟩,⟨⟨Z780,(R Z5120 u84 84),Z780,Z780⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨Z2649,Z7120,Z2649,Z2649⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4739,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5290,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6200,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7766 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4915 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5525 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6460,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6894,Z2489,Z2489⟩,Z3649⟩,⟨⟨Z806,(R (R Z5147 u84 84) u127 127),Z806,Z806⟩,⟨Z1797,Z5826,Z1797,Z1797⟩,⟨(R u56 Z2672 56),Z7200,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4355 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z869 26),(R (R Z5182 u84 84) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u108 Z1858 108),(R (R Z5871 u117 117) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7360 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z298,Z4778,Z298,Z298⟩,⟨Z1127,(R (R Z5429 u29 29) u93 93),Z1127,Z1127⟩,⟨(R u56 Z2047 56),Z6288,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z493,(R Z4962 u117 117),Z493,Z493⟩,⟨Z1379,(R (R Z5559 u29 29) u93 93),Z1379,Z1379⟩,⟨(R u108 Z2288 108),(R Z6538 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3441⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6982 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5228 u29 29) u93 93),Z926,Z926⟩,⟨Z1919,Z6084,Z1919,Z1919⟩,⟨(R u56 Z2830 56),Z7469,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z334,Z4827,Z334,Z334⟩,⟨(R u71 Z1165 71),Z5467,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2105 u43 43),Z6352,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u68 Z574 68),Z4983,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5580 u29 29) u93 93) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6622,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z5741,Z1739,Z1739⟩,⟨Z2620,Z7051,Z2620,Z2620⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4632,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z977,Z5260,Z977,Z977⟩,⟨Z1963,Z6150,Z1963,Z1963⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7634,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4890 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1202 56),(R Z5502 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 Z2177 108),(R Z6412 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z620 u29 29),(R Z5008 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1574 u29 29),(R Z5613 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2434 107),Z6710,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3611⟩,⟨⟨Z787,(R (R Z5126 u84 84) u127 127),Z787,Z787⟩,⟨Z1760,(R Z5775 u117 117),Z1760,Z1760⟩,⟨Z2656,(R Z7132 u28 28),Z2656,Z2656⟩,Z3973⟩⟩,⟨⟨⟨Z247,Z4749,Z247,Z247⟩,⟨Z1079,(R Z5297 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6224,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z440,(R (R Z4923 u29 29) u93 93),Z440,Z440⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5531 u29 29) u93 93) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6476,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3373⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨Z1638,Z5661,Z1638,Z1638⟩,⟨Z2500,Z6899,Z2500,Z2500⟩,Z3666⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨(R Z1814 u67 67),(R (R Z5834 u117 117) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2677 56),Z7237,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4380 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z879 26),Z5212,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6040,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7433,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4812 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5443,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z6304,Z2057,Z2057⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z518 u43 43),(R (R Z4968 u29 29) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1387,(R (R Z5564 u29 29) u93 93),Z1387,Z1387⟩,⟨(R u46 Z2300 46),(R Z6552 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3447⟩,⟨⟨(R u7 Z722 7),(R (R Z5069 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,(R Z6993 u28 28),Z2592,Z2592⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4465 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R (R (R Z5234 u29 29) u93 93) u127 127),Z942,Z942⟩,⟨(R Z1923 u117 117),Z6104,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z7486,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),(R Z4848 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5482,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6364 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u68 Z580 68),(R Z4987 u117 117),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5587,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6646,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3531⟩,⟨⟨Z770,(R (R (R Z5108 u29 29) u84 84) u93 93),Z770,Z770⟩,⟨Z1744,(R (R Z5749 u117 117) u127 127),Z1744,Z1744⟩,⟨Z2635,Z7075,Z2635,Z2635⟩,Z3861⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R Z4659 u117 117),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5267 u127 127),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1975 u110 110),Z6168,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7695 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4904 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u84 84),(R (R Z5513 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6428,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3321⟩,⟨⟨Z629,Z5014,Z629,Z629⟩,⟨(R Z1600 u93 93),(R Z5631 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,Z3619⟩,⟨⟨Z796,(R Z5133 u84 84),Z796,Z796⟩,⟨Z1765,(R Z5782 u127 127),Z1765,Z1765⟩,⟨Z2660,Z7153,Z2660,Z2660⟩,(R (R Z4065 u29 29) u93 93)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4754 u29 29) u84 84) u93 93),Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6236,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u26 Z459 26),Z4929,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1363 u28 28),(R (R Z5536 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6492,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3384⟩,⟨⟨Z680,(R Z5041 u127 127),Z680,Z680⟩,⟨Z1646,(R Z5671 u127 127),Z1646,Z1646⟩,⟨(R u57 Z2512 57),Z6916,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨(R u1 Z828 1),(R Z5165 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,(R Z5842 u127 127),Z1824,Z1824⟩,⟨Z2681,(R Z7248 u28 28),Z2681,Z2681⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4396 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5217,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R Z7444 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4816 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5456,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z6316,Z2071,Z2071⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u107 Z529 107),(R (R Z4973 u29 29) u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1391,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1391,Z1391⟩,⟨Z2336,Z6572,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u71 Z736 71),(R Z5090 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5730,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z7000 u28 28),Z2605,Z2605⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,Z5241,Z961,Z961⟩,⟨Z1928,Z6116,Z1928,Z1928⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7520,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4864 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5487 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6380,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u68 Z586 68),Z4995,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5600,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6664,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3563⟩,⟨⟨Z776,(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),Z776,Z776⟩,⟨Z1752,(R Z5764 u117 117),Z1752,Z1752⟩,⟨Z2644,(R Z7085 u28 28),Z2644,Z2644⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4733 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5273 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6184,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7752 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4910 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5519 u29 29) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6444,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3325⟩,⟨⟨(R Z649 u93 93),Z5019,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5637 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2469 46),Z6890,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3642⟩,⟨⟨Z800,(R Z5141 u84 84),Z800,Z800⟩,⟨(R Z1790 u43 43),(R Z5819 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,Z7170,Z2666,Z2666⟩,Z4072⟩⟩,⟨⟨⟨Z289,(R Z4761 u84 84),Z289,Z289⟩,⟨Z1114,(R (R Z5419 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6252,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z477,(R Z4936 u127 127),Z477,Z477⟩,⟨Z1369,(R (R (R Z5541 u29 29) u93 93) u127 127),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z6508,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3390⟩,⟨⟨(R Z701 u110 110),(R Z5050 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1652,Z5691,Z1652,Z1652⟩,⟨(R u121 Z2542 121),Z6944,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R (R Z5171 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1849 108),(R Z5852 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2686,Z7270,Z2686,Z2686⟩,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4316 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5177 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1854 68),(R Z5864 u117 117),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7290,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R (R Z4767 u84 84) u127 127),Z294,Z294⟩,⟨Z1124,(R (R Z5425 u29 29) u93 93),Z1124,Z1124⟩,⟨(R u56 Z2036 56),Z6272,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z489 u90 90),Z4958,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1375,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1375,Z1375⟩,⟨(R u108 Z2285 108),Z6532,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,Z5709,Z1657,Z1657⟩,⟨Z2570,(R Z6972 u28 28),Z2570,Z2570⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4413 u29 29) u93 93),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5224 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨(R u56 Z2827 56),Z7456,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5463 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),Z6340,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u108 Z3117 108)⟩,⟨⟨Z547,Z4979,Z547,Z547⟩,⟨Z1430,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1430,Z1430⟩,⟨(R Z2346 u110 110),Z6596,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5736,Z1726,Z1726⟩,⟨Z2612,Z7030,Z2612,Z2612⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4557,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u67 67),(R Z5254 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,(R Z6132 u28 28),Z1954,Z1954⟩,⟨(R u56 Z2897 56),(R Z7595 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4883,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u56 Z1197 56),(R Z5495 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2154 46),Z6400,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u108 Z591 108),Z5005,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1563,Z5610,Z1563,Z1563⟩,⟨Z2425,Z6682,Z2425,Z2425⟩,Z3572⟩,⟨⟨Z782,(R Z5121 u84 84),Z782,Z782⟩,⟨Z1757,(R Z5770 u117 117),Z1757,Z1757⟩,⟨Z2651,Z7127,Z2651,Z2651⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4745,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5291 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6208,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7768 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4917 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5526 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2241 107),Z6464,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3337⟩,⟨⟨Z654,(R Z5032 u117 117),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5655,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6895,Z2490,Z2490⟩,Z3651⟩,⟨⟨Z807,(R Z5149 u84 84),Z807,Z807⟩,⟨(R u107 Z1799 107),(R Z5828 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2673 56),(R Z7205 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4367 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z873 26),(R (R Z5183 u84 84) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6030,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2732,(R Z7401 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z304 7),(R Z4783 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R (R Z5430 u29 29) u93 93) u127 127),Z1128,Z1128⟩,⟨Z2048,Z6292,Z2048,Z2048⟩,(R u121 Z3048 121)⟩,⟨⟨Z514,(R Z4965 u127 127),Z514,Z514⟩,⟨Z1381,(R (R Z5560 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u108 Z2294 108),(R Z6542 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),(R Z5065 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5713 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6984,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4429,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R Z5229 u29 29) u93 93),Z935,Z935⟩,⟨(R Z1920 u117 117),Z6092,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2833 56),Z7473,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5469 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6356,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z575,Z4984,Z575,Z575⟩,⟨(R Z1443 u90 90),(R (R (R Z5582 u29 29) u93 93) u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6632,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3522⟩,⟨⟨Z754,(R (R (R Z5104 u29 29) u84 84) u93 93),Z754,Z754⟩,⟨Z1740,(R Z5742 u127 127),Z1740,Z1740⟩,⟨Z2623,Z7063,Z2623,Z2623⟩,Z3858⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z4636 u117 117),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z983,Z5261,Z983,Z983⟩,⟨(R Z1971 u110 110),Z6160,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2939 57),Z7641,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4893 u127 127),Z387,Z387⟩,⟨Z1203,(R (R Z5505 u117 117) u127 127),Z1203,Z1203⟩,⟨(R Z2187 u110 110),Z6416,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3318⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨(R Z1579 u29 29),(R Z5616 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2438 107),Z6712,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3613⟩,⟨⟨Z788,(R Z5127 u84 84),Z788,Z788⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨Z2657,(R Z7135 u28 28),Z2657,Z2657⟩,Z3975⟩⟩,⟨⟨⟨Z259,(R Z4750 u127 127),Z259,Z259⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6226,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u26 Z452 26),Z4925,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5532 u29 29) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6484,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3375⟩,⟨⟨(R u46 Z665 46),Z5037,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1639,(R Z5662 u127 127),Z1639,Z1639⟩,⟨(R Z2504 u110 110),Z6900,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3668⟩,⟨⟨(R u1 Z814 1),(R (R Z5153 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u56 Z2678 56),Z7240,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4384 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),Z5214,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1863 68),Z6044,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7434 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4813 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6308,Z2058,Z2058⟩,Z3071⟩,⟨⟨(R Z519 u43 43),(R (R Z4969 u29 29) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1388,Z1388⟩,⟨(R u46 Z2304 46),(R Z6560 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3469⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2593,(R Z6994 u28 28),Z2593,Z2593⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4473,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z943,Z5235,Z943,Z943⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7502 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4858 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5483,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6368,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z4990 u127 127),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R u126 Z1541 126),Z5588,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6648,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3545⟩,⟨⟨Z771,(R (R (R Z5109 u29 29) u84 84) u93 93),Z771,Z771⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨Z2640,Z7076,Z2640,Z2640⟩,Z3862⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4671 u127 127),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨(R Z1976 u110 110),Z6172,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7732,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4906 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5514 u29 29) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6432,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3322⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R (R Z1601 u93 93) u127 127),Z5632,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),Z6887,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3620⟩,⟨⟨Z797,(R Z5136 u84 84),Z797,Z797⟩,⟨(R Z1787 u43 43),(R (R Z5785 u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2661,Z7157,Z2661,Z2661⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨Z270,(R Z4755 u84 84),Z270,Z270⟩,⟨Z1103,(R Z5306 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6240,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2964 121)⟩,⟨⟨Z467,Z4930,Z467,Z467⟩,⟨(R Z1364 u28 28),(R (R Z5537 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3385⟩,⟨⟨Z683,(R Z5043 u117 117),Z683,Z683⟩,⟨Z1649,Z5680,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6927,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3703⟩,⟨⟨(R u65 Z840 65),(R Z5166 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R Z5843 u117 117),Z1830,Z1830⟩,⟨(R u56 Z2683 56),(R Z7250 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4397 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5218 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z7445 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4818 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5457,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),Z6320,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u107 Z535 107),(R (R Z4974 u29 29) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,(R (R Z5570 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2339,Z6576,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u71 Z739 71),(R Z5091 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5731 u127 127),Z1706,Z1706⟩,⟨Z2607,Z7014,Z2607,Z2607⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5243 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7529 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1189 56),Z5488,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2128 121),Z6382,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R Z4998 u117 117),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,Z3564⟩,⟨⟨Z777,(R Z5115 u84 84),Z777,Z777⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨Z2645,Z7093,Z2645,Z2645⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4734,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5276 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),Z6188,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7753 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4911 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6448,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3326⟩,⟨⟨(R Z650 u93 93),(R Z5020 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5639 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6891 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3644⟩,⟨⟨Z803,(R Z5142 u84 84),Z803,Z803⟩,⟨(R Z1791 u43 43),Z5821,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2667 56),Z7172,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4073⟩⟩,⟨⟨⟨Z290,(R Z4762 u84 84),Z290,Z290⟩,⟨Z1118,(R (R Z5420 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R Z6256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z479,(R (R Z4952 u29 29) u93 93),Z479,Z479⟩,⟨Z1370,(R (R Z5543 u29 29) u93 93),Z1370,Z1370⟩,⟨(R u108 Z2281 108),Z6512,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3422⟩,⟨⟨(R Z702 u110 110),(R (R Z5053 u117 117) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1653,(R Z5692 u127 127),Z1653,Z1653⟩,⟨(R u121 Z2547 121),Z6945,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3755⟩,⟨⟨(R u65 Z849 65),(R Z5172 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,(R Z5853 u117 117),Z1850,Z1850⟩,⟨Z2694,Z7271,Z2694,Z2694⟩,(R (R Z4197 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4328,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5178 u84 84),Z859,Z859⟩,⟨(R u108 Z1855 108),(R (R Z5865 u117 117) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7297 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R (R Z4770 u29 29) u93 93),Z295,Z295⟩,⟨Z1125,(R (R Z5426 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u56 Z2042 56),Z6276,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z490 u90 90),Z4959,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1376,(R (R Z5549 u29 29) u93 93),Z1376,Z1376⟩,⟨(R u108 Z2286 108),(R Z6534 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3430⟩,⟨⟨(R u7 Z710 7),(R Z5061 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z5710,Z1658,Z1658⟩,⟨Z2576,Z6980,Z2576,Z2576⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4415 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5225 u29 29) u93 93),Z917,Z917⟩,⟨Z1899,Z6076,Z1899,Z1899⟩,⟨(R u56 Z2828 56),Z7465,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4824 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),Z6342,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3119⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4980,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1439,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1439,Z1439⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,Z3510⟩,⟨⟨(R u71 Z748 71),(R (R Z5101 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5737 u127 127),Z1729,Z1729⟩,⟨Z2613,Z7034,Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5257 u127 127),Z971,Z971⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7596 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4887,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1200 56),(R Z5498 u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6404,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z5006,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1571,Z5611,Z1571,Z1571⟩,⟨(R Z2427 u43 43),Z6688,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3609⟩,⟨⟨Z783,(R (R Z5123 u84 84) u117 117),Z783,Z783⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨Z2652,(R Z7128 u28 28),Z2652,Z2652⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4746,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6212,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7802,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4920 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6468,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3341⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),Z6896,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3656⟩,⟨⟨Z809,(R Z5150 u84 84),Z809,Z809⟩,⟨(R u107 Z1805 107),(R Z5831 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2674,Z7213,Z2674,Z2674⟩,(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4369 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z875 26),(R Z5185 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1860 68),Z6032,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2735,Z7409,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4799 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5439 u117 117),Z1129,Z1129⟩,⟨(R u56 Z2049 56),Z6296,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z515 u43 43),(R (R Z4966 u29 29) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R (R Z5561 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2295,(R Z6548 u28 28),Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R Z5066 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6990,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4431,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R (R Z5231 u29 29) u93 93) u117 117),Z938,Z938⟩,⟨(R Z1921 u117 117),Z6094,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2834 56),Z7481,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5472 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6360,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u68 Z577 68),Z4985,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6636,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3524⟩,⟨⟨Z758,(R (R (R Z5105 u29 29) u84 84) u93 93),Z758,Z758⟩,⟨Z1741,(R Z5743 u117 117),Z1741,Z1741⟩,⟨Z2632,(R Z7072 u28 28),Z2632,Z2632⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4649,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z992 u28 28),Z5262,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1972 u110 110),Z6162,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),(R Z7650 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4897 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5510 u29 29) u93 93),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6420,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3319⟩,⟨⟨(R Z623 u29 29),(R Z5011 u127 127),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1584,Z5625,Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z6884,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3615⟩,⟨⟨Z790,(R Z5128 u84 84),Z790,Z790⟩,⟨Z1762,(R Z5778 u127 127),Z1762,Z1762⟩,⟨Z2658,Z7143,Z2658,Z2658⟩,(R (R Z3993 u29 29) u93 93)⟩⟩,⟨⟨⟨Z267,(R Z4751 u84 84),Z267,Z267⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6228,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z453,Z4926,Z453,Z453⟩,⟨Z1341,(R (R Z5534 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6486,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3378⟩,⟨⟨(R u46 Z670 46),(R Z5038 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1640,Z5665,Z1640,Z1640⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5155 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5839 u117 117),Z1819,Z1819⟩,⟨(R u56 Z2679 56),Z7243,(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4392 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5215,Z897,Z897⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6046,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7436,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4814 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5453 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,(R Z6310 u28 28),Z2067,Z2067⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z522,(R (R Z4971 u29 29) u93 93),Z522,Z522⟩,⟨Z1389,(R (R Z5566 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2306,(R Z6562 u28 28),Z2306,Z2306⟩,Z3470⟩,⟨⟨(R u7 Z725 7),(R (R Z5072 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z6996 u28 28),Z2596,Z2596⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4521,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z954,Z5237,Z954,Z954⟩,⟨Z1925,Z6112,Z1925,Z1925⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7510,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5484 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6370,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u108 Z582 108),Z4991,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u126 Z1542 126),(R Z5594 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6652,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3546⟩,⟨⟨Z774,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z774,Z774⟩,⟨Z1750,Z5762,Z1750,Z1750⟩,⟨Z2642,Z7077,Z2642,Z2642⟩,Z3863⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4679 u117 117),(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z1027,Z5270,Z1027,Z1027⟩,⟨Z1977,Z6176,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z7739 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5515 u29 29) u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6440,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3323⟩,⟨⟨Z638,Z5016,Z638,Z638⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5634 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u46 Z2458 46),Z6888,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3632⟩,⟨⟨Z798,(R Z5138 u84 84),Z798,Z798⟩,⟨Z1788,(R Z5788 u127 127),Z1788,Z1788⟩,⟨Z2663,Z7158,Z2663,Z2663⟩,(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨⟨Z287,(R Z4757 u84 84),Z287,Z287⟩,⟨Z1105,(R (R Z5309 u117 117) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6244,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z470,Z4931,Z470,Z470⟩,⟨(R Z1365 u28 28),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6496 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3386⟩,⟨⟨Z689,(R Z5046 u127 127),Z689,Z689⟩,⟨Z1650,(R Z5683 u117 117),Z1650,Z1650⟩,⟨(R u121 Z2535 121),Z6935,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R (R Z5168 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5846 u127 127),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 Z2684 56),(R Z7252 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4403 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5221 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7451 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4819 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5458,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,Z6324,Z2078,Z2078⟩,Z3102⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6580,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5092 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2608,Z7017,Z2608,Z2608⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5245,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1937,Z6124,Z1937,Z1937⟩,⟨(R u56 Z2884 56),Z7555,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4867 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),(R Z5490 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,Z3231⟩,⟨⟨(R u108 Z588 108),(R Z5001 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1558,(R Z5604 u117 117),Z1558,Z1558⟩,⟨Z2404,Z6668,Z2404,Z2404⟩,Z3566⟩,⟨⟨Z778,(R Z5116 u84 84),Z778,Z778⟩,⟨Z1754,(R Z5767 u127 127),Z1754,Z1754⟩,⟨Z2646,Z7107,Z2646,Z2646⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4737 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z5285,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6192,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z7757 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4913 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5521 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2226 107),Z6452,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R Z651 u93 93),Z5029,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1606,(R Z5646 u127 127),Z1606,Z1606⟩,⟨(R u108 Z2485 108),Z6892,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3645⟩,⟨⟨Z804,(R (R Z5144 u84 84) u117 117),Z804,Z804⟩,⟨Z1794,(R Z5822 u127 127),Z1794,Z1794⟩,⟨Z2668,Z7186,Z2668,Z2668⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z4763 u84 84),Z291,Z291⟩,⟨Z1119,(R (R Z5421 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z481,Z4954,Z481,Z481⟩,⟨Z1372,(R (R Z5544 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u108 Z2282 108),Z6516,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3424⟩,⟨⟨(R Z703 u110 110),(R Z5056 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1654,Z5693,Z1654,Z1654⟩,⟨(R u121 Z2548 121),(R Z6949 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5173 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5855,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,Z7281,Z2695,Z2695⟩,(R Z4240 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28307 ok28307)
