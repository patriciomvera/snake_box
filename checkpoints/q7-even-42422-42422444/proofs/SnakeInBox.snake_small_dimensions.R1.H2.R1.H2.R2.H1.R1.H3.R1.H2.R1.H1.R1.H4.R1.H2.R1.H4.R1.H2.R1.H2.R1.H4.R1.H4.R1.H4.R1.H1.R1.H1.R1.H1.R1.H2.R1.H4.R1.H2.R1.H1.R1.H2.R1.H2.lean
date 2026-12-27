import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s20777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8633977040986658373676) (lf 57349) (lf 57349)) (node (lf 11879702699) (lf 1144040757645852756) (lf 11879702699) (lf 11879702699)) (lf 7181492323) (lf 3318163)) (node (node (lf 9887652990688889487364) (lf 139646433067060) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11732696719070564040734) (lf 6272559594774731063308) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826438291503) (lf 94567328858156)) (node (node (lf 1253401) (lf 12885688384) (lf 1253401) (lf 1253401)) (node (lf 48933166964805) (lf 108863999754272) (lf 48933166964805) (lf 48933166964805)) (lf 1007723) (lf 8633977029991542095896)) (node (node (lf 88255274378863047984037892) (lf 1144019866924777536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 882806693846089776) (lf 1728707) (lf 1728707)) (lf 3457321) (lf 1026926274868150312))) (node (node (node (lf 1597579) (lf 1035922479141044268) (lf 1597579) (lf 1597579)) (node (lf 106114751766673) (lf 9371981942711529554020) (lf 106114751766673) (lf 106114751766673)) (lf 15369543845) (lf 3457383)) (node (node (lf 1433739) (lf 1117018059967332404) (lf 1433739) (lf 1433739)) (node (lf 175926223028256) (lf 7969759128750899150860) (lf 175926223028256) (lf 175926223028256)) (lf 1958065) (lf 16644137080)) (node (node (lf 119309428007049) (lf 786508) (lf 119309428007049) (lf 119309428007049)) (node (lf 13490512009) (lf 7969759141945038684196) (lf 13490512009) (lf 13490512009)) (lf 3187075) (lf 1116976278525444120)) (node (node (lf 88859811120685952352403462) (lf 1026930672914825288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14967005383) (lf 909834889216999492) (lf 14967005383) (lf 14967005383)) (lf 3522869) (lf 139646433132584))) (node (node (node (lf 11074084997) (lf 1026920777309929524) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 738665111048454152) (lf 1499191) (lf 1499191)) (lf 9076870067985174806694) (lf 3424633)) (node (node (lf 9731940489) (lf 900819986133090358) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 7969732111551181389844) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 83568923836440)) (node (node (lf 6375858207) (lf 16643981402) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7969876235535350530084) (lf 44535388921869) (lf 44535388921869)) (lf 3178765) (lf 426024)) (node (node (lf 129204227498147) (lf 9150639012831959007304) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287234073) (lf 1071975470918910040) (lf 53332287234073) (lf 53332287234073)) (lf 3342661) (lf 1144050653250650152))) (node (node (node (lf 79791760605869320014209030) (lf 105559156588596) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282388647) (lf 7231979435594699227144) (lf 12282388647) (lf 12282388647)) (lf 131407411765419) (lf 3408255)) (node (node (lf 46732801122323) (lf 100062001315894) (lf 46732801122323) (lf 46732801122323)) (node (lf 109964384813188) (lf 7969732114849716273178) (lf 109964384813188) (lf 109964384813188)) (lf 2040055) (lf 819738701508034584)) (node (node (lf 2886000675) (lf 900825484228100160) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 972878685722574886) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 1053942375476805672)) (node (node (lf 96768634470564) (lf 1117018059967332428) (lf 96768634470564) (lf 96768634470564)) (node (lf 12913288357932668928030) (lf 8191327254005001420868) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244369) (lf 109962706092076)))) (node (node (node (node (lf 286727) (lf 94564443062316) (lf 286727) (lf 286727)) (node (lf 11745452199) (lf 1117021358502264922) (lf 11745452199) (lf 11745452199)) (lf 15369789603) (lf 3440993)) (node (node (lf 11611021453) (lf 126450682986548) (lf 11611021453) (lf 11611021453)) (node (lf 140200686117023) (lf 7231790286609372577804) (lf 140200686117023) (lf 140200686117023)) (lf 110621361574202983892762670) (lf 1116992772475125814)) (node (node (lf 48930482233353) (lf 136352327729216) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964745) (lf 972881979022753824) (lf 48933166964745) (lf 48933166964745)) (lf 2089087) (lf 83569326784536)) (node (node (lf 125355869642914) (lf 1116998268757950528) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308436063486623812) (lf 7231979457584931782704) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260715) (lf 1026930672914726952))) (node (node (node (lf 873787397950750852) (lf 1053936877919010860) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 864788446912544912) (lf 666609718919331852) (lf 864788446912544912) (lf 864788446912544912)) (lf 13208400242012121219142) (lf 3457387)) (node (node (lf 927837191354318986) (lf 12214435894) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953567416) (lf 882806691430170636) (lf 12953567416) (lf 12953567416)) (lf 974931) (lf 1144024264971190283)) (node (node (lf 10404368998033136959498) (lf 16643981388) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14564270217) (lf 7969786163542802956324) (lf 14564270217) (lf 14564270217)) (lf 3318163) (lf 9150638986443679940632)) (node (node (lf 126456052433063) (lf 1144024264971288648) (lf 126456052433063) (lf 126456052433063)) (node (lf 1827015) (lf 1071964475802632260) (lf 1827015) (lf 1827015)) (lf 3473719) (lf 136347495645224))) (node (node (node (lf 13221601413) (lf 622644) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 7231871349203642138632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892553) (lf 3539321)) (node (node (lf 1204243) (lf 100061195894838) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 7010555462912068419604) (lf 15235342531) (lf 15235342531)) (lf 991349) (lf 7379472332187444281368)) (node (node (lf 1564831) (lf 15704342624) (lf 1564831) (lf 1564831)) (node (lf 12249124497688531386436) (lf 972867685371740196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3326221) (lf 6040223784)) (node (node (lf 1053936882281627786) (lf 128649974677580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14564270233) (lf 891817185193279550) (lf 14564270233) (lf 14564270233)) (lf 3260743) (lf 900814488306352172))) (node (node (node (lf 109960827576452) (lf 109956263641140) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115288719513) (lf 7305793433487435923464) (lf 106115288719513) (lf 106115288719513)) (lf 130857655943338) (lf 9328558120)) (node (node (lf 10182981044251920580612) (lf 1035927976699232310) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125357748953220) (lf 999900282681540634) (lf 125357748953220) (lf 125357748953220)) (lf 17114783927) (lf 10201284632)) (node (node (lf 15235063971) (lf 105558754033728) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 7305766428382346068006) (lf 14966972615) (lf 14966972615)) (lf 3178785) (lf 688168)) (node (node (lf 96768634421388) (lf 1144042956669141068) (lf 96768634421388) (lf 96768634421388)) (lf 139652943691934) (lf 3375445) (lf 125355869110316)))) (node (node (node (node (lf 548899) (lf 1144008871808434220) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1053967664244621408) (lf 16040452263) (lf 16040452263)) (lf 1876069) (lf 3375461)) (node (node (lf 385055) (lf 126450683035700) (lf 385055) (lf 385055)) (node (lf 1144019871287656622) (lf 7969660049559096819724) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16040943791) (lf 737291)) (node (node (lf 12416393365) (lf 13422559304) (lf 12416393365) (lf 12416393365)) (node (lf 48933703852041) (lf 108857020432416) (lf 48933703852041) (lf 48933703852041)) (lf 14093884496544902398014) (lf 1026904284635758616)) (node (node (lf 1368103) (lf 1144019866924875840) (lf 1368103) (lf 1368103)) (node (lf 14967054547) (lf 7969876242132420296752) (lf 14967054547) (lf 14967054547)) (lf 3178801) (lf 125351037075496))) (node (node (node (lf 2483101701) (lf 9150611975841031946284) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 101164196823048) (lf 12282388643) (lf 12282388643)) (lf 15504007367) (lf 3342703)) (node (node (lf 3288473613) (lf 125356540198966) (lf 3288473613) (lf 3288473613)) (node (lf 1597507) (lf 7305766414088694906892) (lf 1597507) (lf 1597507)) (lf 1007667) (lf 126453166162004)) (node (node (lf 1220749) (lf 15301640276) (lf 1220749) (lf 1220749)) (node (lf 99740291179273090748661770) (lf 101166076264484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3547567) (lf 864785690750451752)) (node (node (lf 26940786647049) (lf 1035937872303882312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777753) (lf 999907981276201030) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 128649974775848))) (node (node (node (lf 73735) (lf 15301640244) (lf 73735) (lf 73735)) (node (lf 105015777091763) (lf 7969786148149640167432) (lf 105015777091763) (lf 105015777091763)) (lf 2040009) (lf 3391869)) (node (node (lf 14161191059) (lf 1053942375476985910) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 101165002522644) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 10200973336)) (node (node (lf 53330676293649) (lf 128658162139236) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436465223) (lf 7969759143044550311974) (lf 5436465223) (lf 5436465223)) (lf 3260687) (lf 136347495333928)) (node (node (lf 26941055131661) (lf 126450683035724) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033349713947) (lf 999903577189777470) (lf 50033349713947) (lf 50033349713947)) (lf 3490121) (lf 94564442865708))) (node (node (node (lf 221195) (lf 1035937872303685684) (lf 221195) (lf 221195)) (node (lf 105565532897432) (lf 7969885227341442498568) (lf 105565532897432) (lf 105565532897432)) (lf 7315742797) (lf 126450682626055)) (node (node (lf 1253523) (lf 8634103147273783115830) (lf 1253523) (lf 1253523)) (node (lf 98531217785703672605851654) (lf 855774093314916384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583256) (lf 128653061865496)) (node (node (lf 12013887651) (lf 1035933474257207360) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 828759099868315690) (lf 53331750412361) (lf 53331750412361)) (lf 3195173) (lf 15435874344)) (node (node (lf 4228259887) (lf 126450683084884) (lf 4228259887) (lf 4228259887)) (lf 53332287299617) (lf 3490133) (lf 864785691555921964)))) (node (node (node (node (lf 1335429) (lf 1035922479140995116) (lf 1335429) (lf 1335429)) (node (lf 11215841098488869093392) (lf 1117021358502264928) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 107598678076771388835266596) (lf 3506533)) (node (node (lf 1302673) (lf 125351037239348) (lf 1302673) (lf 1302673)) (node (lf 1144019320927797406) (lf 7010501415318493364236) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 17114718383) (lf 15435874315)) (node (node (lf 14564139161) (lf 136352864600136) (lf 14564139161) (lf 14564139161)) (node (lf 13490512069) (lf 118753162035232) (lf 13490512069) (lf 13490512069)) (lf 140204243271902) (lf 1026904284635807768)) (node (node (lf 56628540203047) (lf 1035937872303718472) (lf 56628540203047) (lf 56628540203047)) (node (lf 1827033) (lf 972881985465417790) (lf 1827033) (lf 1827033)) (lf 3391797) (lf 125351037141032))) (node (node (node (lf 4630618117) (lf 12214255668) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460461703204) (lf 6125057697579801018376) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 16040911015) (lf 3506547)) (node (node (lf 5435957257) (lf 139650191573046) (lf 5435957257) (lf 5435957257)) (node (lf 5570617411) (lf 7969876222341210996748) (lf 5570617411) (lf 5570617411)) (lf 111830139851395718072385586) (lf 83566373699608)) (node (node (lf 4228128799) (lf 17046683732) (lf 4228128799) (lf 4228128799)) (node (lf 128656485138570) (lf 7305766427282834440228) (lf 128656485138570) (lf 128656485138570)) (lf 3227913) (lf 94564442800168)) (node (node (lf 10994466657705893576714) (lf 8634103157169387765832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 66526426865737) (lf 118759604551760) (lf 66526426865737) (lf 66526426865737)) (lf 3522881) (lf 1117018059967332392))) (node (node (node (lf 40134926082057) (lf 17046683700) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802505339063) (lf 101164197216264) (lf 135802505339063) (lf 135802505339063)) (lf 109412288176133265261609034) (lf 3506557)) (node (node (lf 12013756563) (lf 1026920777310175286) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 7305766418486741418004) (lf 55531042086981) (lf 55531042086981)) (lf 8523800679) (lf 1026904284635496472)) (node (node (lf 87046201075363972919787536) (lf 139653412798566) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6375989323) (lf 882806693175001126) (lf 6375989323) (lf 6375989323)) (lf 3227925) (lf 100061598367784)) (node (node (lf 97318390292645) (lf 128649974775884) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826911) (lf 7969885260326791331908) (lf 1826911) (lf 1826911)) (lf 3391821) (lf 819749695282135084))) (node (node (node (lf 1269899) (lf 6040420404) (lf 1269899) (lf 1269899)) (node (lf 136352328261784) (lf 5682263784414951669772) (lf 136352328261784) (lf 136352328261784)) (lf 7315497005) (lf 94567328546860)) (node (node (lf 1302675) (lf 109964048269376) (lf 1302675) (lf 1302675)) (node (lf 15503794375) (lf 101166210138144) (lf 15503794375) (lf 15503794375)) (lf 16712130745) (lf 864774697781821464)) (node (node (lf 55528357437477) (lf 105559559405632) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502292496) (lf 972870983906623530) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227943) (lf 105558217064488)) (node (node (lf 7449468971) (lf 1035953265466703956) (lf 7449468971) (lf 7449468971)) (lf 1859683) (lf 3440987) (lf 900814488574951468))))) (node (node (node (node (node (lf 90117) (lf 9150485875051465343020) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 1144050653250650196) (lf 11879702695) (lf 11879702695)) (lf 15504023779) (lf 3342687)) (node (node (lf 9887797105876965343236) (lf 6040485940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106115691372703) (lf 6493920523659648335884) (lf 106115691372703) (lf 106115691372703)) (lf 13503516619794991923246) (lf 94567328907308)) (node (node (lf 18143619751945) (lf 125357211287616) (lf 18143619751945) (lf 18143619751945)) (node (lf 40136939708425) (lf 12348686368) (lf 40136939708425) (lf 40136939708425)) (lf 1007707) (lf 9150485864056349065240)) (node (node (lf 125905692565667) (lf 105559559454784) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728659) (lf 101166881570864) (lf 1728659) (lf 1728659)) (lf 3522857) (lf 109956263641128))) (node (node (node (lf 1335443) (lf 1053936877918961708) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 9371999957110039068772) (lf 12953460909) (lf 12953460909)) (lf 125909249589412) (lf 3539303)) (node (node (lf 1433759) (lf 1144039658134208564) (lf 1433759) (lf 1433759)) (node (lf 175926222913568) (lf 828759097855049740) (lf 175926222913568) (lf 175926222913568)) (lf 1949872) (lf 900825483422728199)) (node (node (lf 972878684850651272) (lf 15301640268) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 14564270277) (lf 828759099465662500) (lf 14564270277) (lf 14564270277)) (lf 3227907) (lf 8486529178191163850776)) (node (node (lf 100067236438178) (lf 1035937872303784008) (lf 100067236438178) (lf 100067236438178)) (node (lf 1827027) (lf 107764488208452) (lf 1827027) (lf 1827027)) (lf 3359031) (lf 6443188264))) (node (node (node (lf 13221568645) (lf 1035927976698888244) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680295) (lf 7969732104954111623176) (lf 34638307680295) (lf 34638307680295)) (lf 1892581) (lf 3449251)) (node (node (lf 11879456909) (lf 900819986669961270) (lf 11879456909) (lf 11879456909)) (node (lf 15235326147) (lf 828753600833699860) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 1026904284635398168)) (node (node (lf 1302683) (lf 17046683738) (lf 1302683) (lf 1302683)) (node (lf 59928551710789) (lf 891802891542118436) (lf 59928551710789) (lf 59928551710789)) (lf 3195149) (lf 105557411659816)) (node (node (lf 783720904639398026) (lf 9372062992111659581512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769369) (lf 7305793463174249873470) (lf 66526963769369) (lf 66526963769369)) (lf 3162439) (lf 819749693805723692))) (node (node (node (lf 110511187435657) (lf 105559559241780) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292327) (lf 7305766411889671651336) (lf 12819292327) (lf 12819292327)) (lf 129207851638955) (lf 3441023)) (node (node (lf 46732801155093) (lf 1026920777310224438) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026930679425286276) (lf 828753601236353050) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712130743) (lf 109961363914776)) (node (node (lf 11208532131) (lf 900825484630753344) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 999900283486847014) (lf 13893198023) (lf 13893198023)) (lf 3244315) (lf 12885426216)) (node (node (lf 792728653582860428) (lf 1144039658134208588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12913288357382577569822) (lf 972886377069412422) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260753) (lf 11543347244)))) (node (node (node (node (lf 286731) (lf 1026915279751970860) (lf 286731) (lf 286731)) (node (lf 12819226795) (lf 1144042956669141082) (lf 12819226795) (lf 12819226795)) (lf 15772475619) (lf 3490145)) (node (node (lf 11610988677) (lf 136347495596084) (lf 11610988677) (lf 11610988677)) (node (lf 140200551833775) (lf 7305577262904345001996) (lf 140200551833775) (lf 140200551833775)) (lf 16040943847) (lf 622603)) (node (node (lf 1261056276323049492) (lf 13422395464) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 48933703852101) (lf 999903577189629984) (lf 48933703852101) (lf 48933703852101)) (lf 69826438225983) (lf 1026904284635693080)) (node (node (lf 1026915284114751620) (lf 1026926274868412480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308436063486623764) (lf 7305766433879904206896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309867) (lf 1117002666804314152))) (node (node (node (lf 1089541) (lf 1116987273641721900) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 101166210834470) (lf 1466419) (lf 1466419)) (lf 13208400242012121219110) (lf 3244399)) (node (node (lf 1187857) (lf 12214501430) (lf 1187857) (lf 1187857)) (node (lf 12953567408) (lf 101164465651724) (lf 12953567408) (lf 12953567408)) (lf 974899) (lf 6040420359)) (node (node (lf 86871821664394) (lf 17046683724) (lf 86871821664394) (lf 86871821664394)) (node (lf 972888033719779464) (lf 855785095276511268) (lf 972888033719779464) (lf 972888033719779464)) (lf 3350935) (lf 9372062965723380514840)) (node (node (lf 26940786663461) (lf 1053952271081750600) (lf 26940786663461) (lf 26940786663461)) (node (lf 2023647) (lf 909835988728627270) (lf 2023647) (lf 2023647)) (lf 3522871) (lf 139646433181736))) (node (node (node (lf 11074183301) (lf 688180) (lf 11074183301) (lf 11074183301)) (node (lf 1396180759832092722) (lf 7969741112153366380552) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16711999689) (lf 3187075)) (node (node (lf 1812111379) (lf 100062001201206) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 855785094202769428) (lf 14161633475) (lf 14161633475)) (lf 958565) (lf 774702704428941336)) (node (node (lf 1826975) (lf 16643981408) (lf 1826975) (lf 1826975)) (node (lf 12249124497688531337228) (lf 8191327236412815376420) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3162383) (lf 6442876968)) (node (node (lf 1053937981793255562) (lf 136347495596108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711884953) (lf 7969885257028256448574) (lf 16711884953) (lf 16711884953)) (lf 3293511) (lf 94563100688428))) (node (node (node (lf 109961364447364) (lf 109956800512052) (lf 109961364447364) (lf 109961364447364)) (node (lf 136902151184567) (lf 882780299124572168) (lf 136902151184567) (lf 136902151184567)) (lf 129207784521898) (lf 1138728)) (node (node (lf 10268876933) (lf 1053942375477149750) (lf 10268876933) (lf 10268876933)) (node (lf 1630279) (lf 855768596964950042) (lf 1630279) (lf 1630279)) (lf 2023655) (lf 10201333784)) (node (node (lf 11476983971) (lf 105559156686912) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 855775194034716710) (lf 16040714439) (lf 16040714439)) (lf 3244321) (lf 737320)) (node (node (lf 1433647) (lf 1144050653250650188) (lf 1433647) (lf 1433647)) (lf 53332690018385) (lf 3391829) (lf 128654404042796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564040474668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 1144039658134208608) (lf 16040583343) (lf 16040583343)) (lf 13134604257418382426180) (lf 3391845)) (node (node (lf 647199) (lf 128649974726708) (lf 647199) (lf 647199)) (node (lf 1144019871287656606) (lf 8191020978444014092300) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 17114718439) (lf 1138778)) (node (node (lf 14563877013) (lf 125357748158536) (lf 14563877013) (lf 14563877013)) (node (lf 12101460473106039095364) (lf 972886377069330464) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 140204310388959) (lf 1035911484024717336)) (node (node (lf 30239724216359) (lf 109956800544840) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564352199) (lf 882809992917844030) (lf 14564352199) (lf 14564352199)) (lf 3244337) (lf 128649974612008))) (node (node (node (lf 4630585349) (lf 9371972904725949218860) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 891787497707929608) (lf 12282388627) (lf 12282388627)) (lf 15504007335) (lf 3482023)) (node (node (lf 5435957261) (lf 126456051843126) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 855760900383555596) (lf 4765294659) (lf 4765294659)) (lf 811091) (lf 139646433132555)) (node (node (lf 10335977612) (lf 15435874388) (lf 10335977612) (lf 10335977612)) (node (lf 99740291233317385788735498) (lf 972878685588357156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3383707) (lf 900814488306286632)) (node (node (lf 1333088032240467976) (lf 1053952271081799752) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53332287332425) (lf 1071965575314260038) (lf 53332287332425) (lf 53332287332425)) (lf 3375425) (lf 136347495694376))) (node (node (node (lf 319495) (lf 15435874356) (lf 319495) (lf 319495)) (node (lf 101717107957927) (lf 855785093397463048) (lf 101717107957927) (lf 101717107957927)) (lf 136354878750920) (lf 3416479)) (node (node (lf 1269907) (lf 1116992771199696950) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 972878684514615316) (lf 46734412161093) (lf 46734412161093)) (lf 8523817079) (lf 900803493190074392)) (node (node (lf 10625612834976808763408) (lf 136354743648356) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6376005711) (lf 828759099599880230) (lf 6376005711) (lf 6376005711)) (lf 3293455) (lf 139646432870440)) (node (node (lf 24741897609229) (lf 128649974726732) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765696389844703002698) (lf 1071961172301447230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162443) (lf 1053936877918650412))) (node (node (node (lf 352267) (lf 1117002666804314164) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 972852292208951304) (lf 136352328261814) (lf 136352328261814)) (lf 7315742765) (lf 126453166161960)) (node (node (lf 12282224793) (lf 9371972910223507357750) (lf 12282224793) (lf 12282224793)) (node (lf 12027736546106405347334) (lf 882795691481792544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 206716307161204) (lf 136349643374616)) (node (node (lf 15235113123) (lf 1053947873035124800) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 972878685991010346) (lf 53331750395977) (lf 53331750395977)) (lf 3227941) (lf 15704342568)) (node (node (lf 7449485359) (lf 128649974775892) (lf 7449485359) (lf 7449485359)) (lf 1585320401457315920) (lf 3539285) (lf 864785692495446060)))) (node (node (node (node (lf 1597573) (lf 1053936877918912556) (lf 1597573) (lf 1597573)) (node (lf 11215908654132681310224) (lf 1144042956669141088) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 13134604257418382180388) (lf 3539301)) (node (node (lf 1433745) (lf 126450683084852) (lf 1433745) (lf 1433745)) (node (lf 1581121) (lf 828753600296828940) (lf 1581121) (lf 1581121)) (lf 140203773485263) (lf 15436177510)) (node (node (lf 101715094446217) (lf 139651399532616) (lf 101715094446217) (lf 101715094446217)) (node (lf 110514274869385) (lf 828753601907441700) (lf 110514274869385) (lf 110514274869385)) (lf 140204243271870) (lf 1116976278525394968)) (node (node (lf 88858040197222780681601030) (lf 1053952271081635912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16577667271) (lf 999903583229689918) (lf 16577667271) (lf 16577667271)) (lf 3424565) (lf 126450682986536))) (node (node (node (lf 4630683653) (lf 900819985864507444) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703188) (lf 828752500516749320) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16577781959) (lf 3252619)) (node (node (lf 3288604689) (lf 864791189650931766) (lf 3288604689) (lf 3288604689)) (node (lf 6644359235) (lf 101165002129428) (lf 6644359235) (lf 6644359235)) (lf 2023651) (lf 10200875032)) (node (node (lf 6375612447) (lf 15301640282) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576127045770) (lf 855774094523088932) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3260681) (lf 1116987273641295912)) (node (node (lf 90068884478223274941366282) (lf 9371972920119112007752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972287513) (lf 122058139484240) (lf 48933972287513) (lf 48933972287513)) (lf 3547567) (lf 1144039658134208552))) (node (node (node (lf 79790579942186610048679940) (lf 900825483422728244) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416639143) (lf 972878683709308936) (lf 12416639143) (lf 12416639143)) (lf 109412288176133265261609002) (lf 3539325)) (node (node (lf 14161240211) (lf 1035927976699134006) (lf 14161240211) (lf 14161240211)) (node (lf 97926090784102505085681668) (lf 855765298430066708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523800631) (lf 100065759117336)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 891813892429758502) (lf 7449731147) (lf 7449731147)) (lf 3408153) (lf 100062001020968)) (node (node (lf 97318390292621) (lf 139646433230924) (lf 97318390292621) (lf 97318390292621)) (node (lf 69825498701915) (lf 909834882237677636) (lf 69825498701915) (lf 69825498701915)) (lf 3457357) (lf 819749696221659180))) (node (node (node (lf 1400971) (lf 126450682921012) (lf 1400971) (lf 1400971)) (node (lf 1564735) (lf 666609712812425228) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 819749699509993516)) (node (node (lf 1499283) (lf 12885524544) (lf 1499283) (lf 1499283)) (node (lf 1035941177416278210) (lf 972870983906312224) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16711884985) (lf 900803493458673688)) (node (node (lf 55528894308389) (lf 1035933474257272896) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396644407632502259728) (lf 8191327239711350259754) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3309863) (lf 105558753935400)) (node (node (lf 4228243495) (lf 1053967664244621396) (lf 4228243495) (lf 4228243495)) (lf 6913040483) (lf 3490139) (lf 900814489111822380))))) (node (node (node (node (node (lf 286725) (lf 94563637755948) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 136347495694426) (lf 12819243183) (lf 12819243183)) (lf 15772459235) (lf 3375457)) (node (node (lf 81000834017446539126980612) (lf 6443139124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 140200686117047) (lf 828743704692031500) (lf 140200686117047) (lf 140200686117047)) (lf 13503584176538449985582) (lf 125353654517812)) (node (node (lf 48930482233365) (lf 126456722931776) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852103) (lf 118759604551712) (lf 48933703852103) (lf 48933703852103)) (lf 1007725) (lf 83568521478168)) (node (node (lf 125905692565637) (lf 1026926274868363328) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734814781461) (lf 972878686393663536) (lf 46734814781461) (lf 46734814781461)) (lf 3162411) (lf 109956800512040))) (node (node (node (lf 1597587) (lf 1116987273641672748) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 9372063010803357253738) (lf 11879686289) (lf 11879686289)) (lf 1892455) (lf 3359083)) (node (node (lf 1695903) (lf 1144042956669141044) (lf 1695903) (lf 1695903)) (node (lf 106115691389105) (lf 7010555458514021908492) (lf 106115691389105) (lf 106115691389105)) (lf 1007735) (lf 109957605818375)) (node (node (lf 1269787) (lf 15435874380) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 7305703376888051138596) (lf 119310502109321) (lf 119310502109321)) (lf 3252619) (lf 9150620972045170425880)) (node (node (lf 126455515504802) (lf 1053952271081701448) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728711) (lf 972885284000301124) (lf 1728711) (lf 1728711)) (lf 3408183) (lf 126450683035688))) (node (node (node (lf 10000375941) (lf 12885426228) (lf 10000375941) (lf 10000375941)) (node (lf 65425170161703) (lf 828753600028393480) (lf 65425170161703) (lf 65425170161703)) (lf 16711999717) (lf 3473785)) (node (node (lf 11879456905) (lf 900819987475267638) (lf 11879456905) (lf 11879456905)) (node (lf 13624729795) (lf 7010510426915794632724) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 1143997876691861528)) (node (node (lf 12819095707) (lf 15301640288) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 7969885242734605287460) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 5100699688)) (node (node (lf 8633859947400709554314) (lf 6040485964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426767385) (lf 882809985938522174) (lf 66526426767385) (lf 66526426767385)) (lf 3211591) (lf 11543150636))) (node (node (node (lf 83572548509828) (lf 1026926274868150324) (lf 83572548509828) (lf 83572548509828)) (node (lf 16577454263) (lf 855758701360300040) (lf 16577454263) (lf 16577454263)) (lf 130857656139978) (lf 3539327)) (node (node (lf 46732801122309) (lf 1116992771199811638) (lf 46732801122309) (lf 46732801122309)) (node (lf 1026930679425286276) (lf 7969759136447480545306) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114783975) (lf 10201169944)) (node (node (lf 11476967587) (lf 900825485033406528) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 1071957877524906022) (lf 14966972619) (lf 14966972619)) (lf 3277083) (lf 13422362664)) (node (node (lf 96768634470540) (lf 1144040757645852748) (lf 96768634470540) (lf 96768634470540)) (node (lf 17114587343) (lf 8191327257303536304202) (lf 17114587343) (lf 17114587343)) (lf 3293521) (lf 11543461932)))) (node (node (node (node (lf 548875) (lf 1053936877918847020) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 1144050653250650202) (lf 16040452267) (lf 16040452267)) (lf 15772442819) (lf 3514795)) (node (node (lf 774698310208405636) (lf 139646433132596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 140200551833759) (lf 7453151215494289850380) (lf 140200551833759) (lf 140200551833759)) (lf 17114718443) (lf 1138764)) (node (node (lf 10330573015638421438472) (lf 13422461000) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 44535120437257) (lf 972885277557686304) (lf 44535120437257) (lf 44535120437257)) (lf 14093884496544902529118) (lf 1035911484024651800)) (node (node (lf 125355399856260) (lf 1035933474257371200) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308434414017740820) (lf 855780691592855600) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326251) (lf 5637767208))) (node (node (node (lf 872488965) (lf 8486529189186280128556) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 118759604838488) (lf 3691421747) (lf 3691421747)) (lf 13208400238163494748198) (lf 3285391)) (node (node (lf 1140957193) (lf 12214550582) (lf 1140957193) (lf 1140957193)) (node (lf 106115624272048) (lf 972878683977744396) (lf 106115624272048) (lf 106115624272048)) (lf 1007715) (lf 6040420363)) (node (node (lf 10403094669) (lf 737364) (lf 10403094669) (lf 10403094669)) (node (lf 1663051) (lf 882806693040783396) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 819749693805658152)) (node (node (lf 22542605918217) (lf 1117002666804461640) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023623) (lf 108863999836230) (lf 2023623) (lf 2023623)) (lf 3277119) (lf 125351037239336))) (node (node (node (lf 13221666949) (lf 737332) (lf 13221666949) (lf 13221666949)) (node (lf 1396180759362289702) (lf 7969759126551875895304) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 2040037) (lf 3219847)) (node (node (lf 1220755) (lf 1026920777310109750) (lf 1220755) (lf 1220755)) (node (lf 15235375299) (lf 882806691967041556) (lf 15235375299) (lf 15235375299)) (lf 958549) (lf 774702704831594520)) (node (node (lf 14966841503) (lf 17046683744) (lf 14966841503) (lf 14966841503)) (node (lf 1695823) (lf 8781623046772594769956) (lf 1695823) (lf 1695823)) (lf 3211535) (lf 125351036878888)) (node (node (lf 1417261) (lf 139646433132620) (lf 1417261) (lf 1417261)) (node (lf 136354006106264) (lf 909831583702794302) (lf 136354006106264) (lf 136354006106264)) (lf 3342663) (lf 94563637559340))) (node (node (node (lf 109961364504713) (lf 109957605818420) (lf 109961364504713) (lf 109961364504713)) (node (lf 136901614297241) (lf 7969876220142187741192) (lf 136901614297241) (lf 136901614297241)) (lf 1071985919098699946) (lf 109955994943499)) (node (node (lf 83572884127876) (lf 1116992771199860790) (lf 83572884127876) (lf 83572884127876)) (node (lf 56629748359235) (lf 7969849208440028119066) (lf 56629748359235) (lf 56629748359235)) (lf 2023607) (lf 125354526933016)) (node (node (lf 12013854883) (lf 105559559340096) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 7969849215037097885734) (lf 16040845519) (lf 16040845519)) (lf 3277089) (lf 786472)) (node (node (lf 3288719403) (lf 125351037190228) (lf 3288719403) (lf 3288719403)) (lf 53332690018337) (lf 3424597) (lf 136350985551916)))) (node (node (node (node (lf 1138821) (lf 94564443127852) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 1117019159478976608) (lf 1450033) (lf 1450033)) (lf 13134604257418382426148) (lf 3424613)) (node (node (lf 81605370723245044590002182) (lf 136347495645236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1144019871287591070) (lf 8781316788803793485836) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16040911023) (lf 15301640203)) (node (node (lf 12416393353) (lf 126457259802696) (lf 12416393353) (lf 12416393353)) (node (lf 12101460473106039078920) (lf 972888576092618784) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140204310388927) (lf 1053925882802634776)) (node (node (lf 56628003282983) (lf 109957605851208) (lf 56628003282983) (lf 56628003282983)) (node (lf 1777875) (lf 891817192172601406) (lf 1777875) (lf 1777875)) (lf 3309873) (lf 136347495530536))) (node (node (node (lf 1409392645) (lf 9150638997438796218412) (lf 1409392645) (lf 1409392645)) (node (lf 100067571941522) (lf 74772159660040) (lf 100067571941522) (lf 100067571941522)) (lf 16577847527) (lf 3359091)) (node (node (lf 2214731785) (lf 128655075131446) (lf 2214731785) (lf 2214731785)) (node (lf 5033730115) (lf 7969849200743446724620) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 136348770959456)) (node (node (lf 1302559) (lf 15704342612) (lf 1302559) (lf 1302559)) (node (lf 113263322349706) (lf 999900283352629284) (lf 113263322349706) (lf 113263322349706)) (lf 3178761) (lf 94563637493800)) (node (node (lf 1333091880732491784) (lf 1117002666804510792) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 66526963769429) (lf 111063023091786) (lf 66526963769429) (lf 66526963769429)) (lf 3408193) (lf 139646433230888))) (node (node (node (lf 581639) (lf 15704342580) (lf 581639) (lf 581639)) (node (lf 12416639155) (lf 882806691161735176) (lf 12416639155) (lf 12416639155)) (lf 1925227) (lf 3441021)) (node (node (lf 1466515) (lf 1144014369366573110) (lf 1466515) (lf 1466515)) (node (lf 55530505183301) (lf 999900282278887444) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 83568521281560)) (node (node (lf 10625756950164884619280) (lf 139653278580836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449747535) (lf 7969786164642314584102) (lf 7449747535) (lf 7449747535)) (lf 3326223) (lf 12214255656)) (node (node (lf 26941055082509) (lf 136347495645260) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765696389844703002650) (lf 8191327250706466537534) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195211) (lf 1116987273641361452))) (node (node (node (lf 614411) (lf 1144024264971190324) (lf 614411) (lf 614411)) (node (lf 136351858475160) (lf 8191327221019652587528) (lf 136351858475160) (lf 136351858475160)) (lf 7315693645) (lf 128652189450280)) (node (node (lf 1302681) (lf 9371981917422762115126) (lf 1302681) (lf 1302681)) (node (lf 12027736546106338197510) (lf 999889283538255904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1693419988264583256) (lf 139648178307096)) (node (node (lf 1351717) (lf 1116998268757835840) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 999900283755282474) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162407) (lf 16643981352)) (node (node (lf 3154468903) (lf 136347495694420) (lf 3154468903) (lf 3154468903)) (lf 1585320401457315872) (lf 3359067) (lf 8412580083304722071596)))) (node (node (node (node (lf 1204363) (lf 1116987273641623596) (lf 1204363) (lf 1204363)) (node (lf 11879702701) (lf 1144050653250650208) (lf 11879702701) (lf 11879702701)) (lf 15369789637) (lf 3408231)) (node (node (lf 1695889) (lf 136347495694388) (lf 1695889) (lf 1695889)) (node (lf 35738356162593) (lf 7010510422517748121612) (lf 35738356162593) (lf 35738356162593)) (lf 140203773485231) (lf 15704612970)) (node (node (lf 119307280490633) (lf 688204) (lf 119307280490633) (lf 119307280490633)) (node (lf 14564270279) (lf 7969741127546529169444) (lf 14564270279) (lf 14564270279)) (lf 140204243140798) (lf 1035911484024815640)) (node (node (lf 88859811084653856798556166) (lf 1117002666804346952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777863) (lf 1071961177267748926) (lf 1777863) (lf 1777863)) (lf 3473717) (lf 128649974677544))) (node (node (node (lf 9463472261) (lf 100060658843700) (lf 9463472261) (lf 9463472261)) (node (lf 11363716796102272647188) (lf 7231862342004387381256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16577781927) (lf 3375481)) (node (node (lf 5436088337) (lf 864791190053584950) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 7010501419716539875348) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 864774695634141208)) (node (node (lf 4228112411) (lf 15435874394) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 7969849213937586257956) (lf 44535388921925) (lf 44535388921925)) (lf 3293449) (lf 1144008871808172072)) (node (node (lf 10994736874783047434250) (lf 8634112164368642523208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426865689) (lf 130854232637520) (lf 66526426865689) (lf 66526426865689)) (lf 3195205) (lf 1144040757645852712))) (node (node (node (lf 79791760533807327459983364) (lf 105558217064500) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16577405111) (lf 999900281473581064) (lf 16577405111) (lf 16577405111)) (lf 131407411962059) (lf 3359103)) (node (node (lf 1220629) (lf 1053942375477051446) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 7969849205141493235732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798647) (lf 819738700702728216)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 909828290939273254) (lf 6375989319) (lf 6375989319)) (lf 3522841) (lf 1026920777309929512)) (node (node (lf 95119232770189) (lf 1035953265466703948) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825498701903) (lf 7969903274725300846660) (lf 69825498701903) (lf 69825498701903)) (lf 3178833) (lf 8412535047308448284716))) (node (node (node (lf 1663115) (lf 128649974612020) (lf 1663115) (lf 1663115)) (node (lf 69823350956087) (lf 6051198665889813790732) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324327) (lf 11543863340)) (node (node (lf 1499295) (lf 12885590080) (lf 1499295) (lf 1499295)) (node (lf 1646665) (lf 855780690384781344) (lf 1646665) (lf 1646665)) (lf 136905708208312) (lf 900803493995544600)) (node (node (lf 55528894341157) (lf 1053947873035190336) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 8781623050071129653290) (lf 1728595) (lf 1728595)) (lf 3326247) (lf 105559156588584)) (node (node (lf 7449468967) (lf 1144039658134208596) (lf 7449468967) (lf 7449468967)) (lf 7181475939) (lf 3162463) (lf 900814489917128748))))) (node (node (node (node (node (lf 548869) (lf 94564040409132) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 139646433230938) (lf 16040468655) (lf 16040468655)) (lf 15369789635) (lf 3408225)) (node (node (lf 9887797121270329483274) (lf 125351037141044) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 140200686117039) (lf 7010429357724455305228) (lf 140200686117039) (lf 140200686117039)) (lf 13503584176538181550126) (lf 12214951990)) (node (node (lf 48929945329673) (lf 128655746220096) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453641) (lf 104458973855776) (lf 44535120453641) (lf 44535120453641)) (lf 208915397509228) (lf 83568924131352)) (node (node (lf 94569074278532) (lf 1035933474257322048) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933972254741) (lf 999900284157935664) (lf 48933972254741) (lf 48933972254741)) (lf 3195179) (lf 109957605818408))) (node (node (node (lf 1597603) (lf 1026915279752134700) (lf 1597603) (lf 1597603)) (node (lf 12953460881) (lf 666609718516678668) (lf 12953460881) (lf 12953460881)) (lf 61029808136231) (lf 3441003)) (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (node (lf 106115624272048) (lf 855785093665898508) (lf 106115624272048) (lf 106115624272048)) (lf 974947) (lf 109957605818379)) (node (node (lf 1270031589404983306) (lf 15704342604) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13490495625) (lf 792723699739787300) (lf 13490495625) (lf 13490495625)) (lf 3293443) (lf 9371981900930087698456)) (node (node (lf 126456052375714) (lf 1117002666804412488) (lf 126456052375714) (lf 126456052375714)) (node (lf 16577716423) (lf 999906881764573252) (lf 16577716423) (lf 16577716423)) (lf 3424567) (lf 128649974726696))) (node (node (node (lf 11074117765) (lf 13422362676) (lf 11074117765) (lf 11074117765)) (node (lf 1396149973036711974) (lf 7010510420318724866056) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 2040039) (lf 3506553)) (node (node (lf 96766755176584) (lf 9150485880549023481910) (lf 96766755176584) (lf 96766755176584)) (node (lf 14161600707) (lf 7969759133148945661972) (lf 14161600707) (lf 14161600707)) (lf 135255098540210) (lf 774702702281457688)) (node (node (lf 14966579355) (lf 15435874400) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 7969903257133114802212) (lf 44535388872717) (lf 44535388872717)) (lf 3293453) (lf 5637570600)) (node (node (lf 1053937981860438154) (lf 126450682986572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16711885001) (lf 7969876249829001691198) (lf 16711885001) (lf 16711885001)) (lf 3227975) (lf 864785690750517292))) (node (node (node (lf 900803498022609028) (lf 1035933474257109044) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9076653869361651925158) (lf 7969849198544423469064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130857656139946) (lf 864774695634010119)) (node (node (lf 10182836929063844724740) (lf 1026920777310273590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 125357547602052) (lf 972878684917268506) (lf 125357547602052) (lf 125357547602052)) (lf 2089207) (lf 10201235480)) (node (node (lf 12013838499) (lf 9150485886046581620800) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 7231979452087373643814) (lf 16040714443) (lf 16040714443)) (lf 3293467) (lf 622632)) (node (node (lf 95119165653132) (lf 1117021358502264908) (lf 95119165653132) (lf 95119165653132)) (node (lf 17114587295) (lf 1071975465952673872) (lf 17114587295) (lf 17114587295)) (lf 3342673) (lf 11543511084)))) (node (node (node (node (lf 548883) (lf 1116987273641558060) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 1035953265466703968) (lf 12819226791) (lf 12819226791)) (lf 15772442787) (lf 3539297)) (node (node (lf 139271) (lf 125351037190196) (lf 139271) (lf 139271)) (node (lf 864796144030826654) (lf 666609716033650700) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040943823) (lf 688139)) (node (node (lf 10268876937) (lf 13422510152) (lf 10268876937) (lf 10268876937)) (node (lf 48933166948361) (lf 999906875724562464) (lf 48933166948361) (lf 48933166948361)) (lf 14093884496544902529086) (lf 1116976278525280280)) (node (node (lf 125355869642884) (lf 1116998268757999680) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308436063486509076) (lf 7969849220534656024624) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3522861) (lf 6040420392))) (node (node (node (lf 1409359877) (lf 8634103141776224976940) (lf 1409359877) (lf 1409359877)) (node (lf 3557187603) (lf 5460866824533992112136) (lf 3557187603) (lf 3557187603)) (lf 16040911075) (lf 3309935)) (node (node (lf 2214731789) (lf 12214599734) (lf 2214731789) (lf 2214731789)) (node (lf 12953518256) (lf 7231979437793722482700) (lf 12953518256) (lf 12953518256)) (lf 1007699) (lf 136348770959436)) (node (node (lf 1269901) (lf 786516) (lf 1269901) (lf 1269901)) (node (lf 58829979623499) (lf 891813892295540772) (lf 58829979623499) (lf 58829979623499)) (lf 3514795) (lf 11543085096)) (node (node (lf 26940786663433) (lf 1144024264971337800) (lf 26940786663433) (lf 26940786663433)) (node (lf 1108007568621060294) (lf 972886383511928902) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3309887) (lf 126450683084840))) (node (node (node (lf 13221798021) (lf 786484) (lf 13221798021) (lf 13221798021)) (node (lf 1396180759832092710) (lf 828759097586614280) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1876169) (lf 3375485)) (node (node (lf 12013707411) (lf 1035927976699068470) (lf 12013707411) (lf 12013707411)) (node (lf 8338874188302428700867) (lf 891813891221798932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958517) (lf 8412490000317058220056)) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465227) (lf 828755801064947750) (lf 5436465227) (lf 5436465227)) (lf 3244303) (lf 126450682724392)) (node (node (lf 26941055131685) (lf 125351037190220) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909840411) (lf 972881979022901310) (lf 52232909840411) (lf 52232909840411)) (lf 3457353) (lf 94564040212524))) (node (node (node (lf 106507) (lf 1026930672914726964) (lf 106507) (lf 106507)) (node (lf 136902151184537) (lf 891787498379329544) (lf 136902151184537) (lf 136902151184537)) (lf 7315742821) (lf 125353654517800)) (node (node (lf 12282175635) (lf 8486529194683838267446) (lf 12282175635) (lf 12282175635)) (node (lf 12027628456416746422278) (lf 101166075904032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2039929) (lf 126454038577176)) (node (node (lf 15235080355) (lf 1026926274868248640) (lf 15235080355) (lf 15235080355)) (node (lf 1071978770998051014) (lf 972868784883367974) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326241) (lf 15301640232)) (node (node (lf 3288719399) (lf 136347495645268) (lf 3288719399) (lf 3288719399)) (lf 53332689952801) (lf 3473749) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 1026915279752036396) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 1144040757645852768) (lf 35737416605737) (lf 35737416605737)) (lf 13134604253569890156580) (lf 3457381)) (node (node (lf 1187979) (lf 139646433181748) (lf 1187979) (lf 1187979)) (node (lf 9371810785588483047582) (lf 828752500785184780) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114718415) (lf 15301959780)) (node (node (lf 14563877001) (lf 128656283091016) (lf 14563877001) (lf 14563877001)) (node (lf 119310502125765) (lf 999910174259494944) (lf 119310502125765) (lf 119310502125765)) (lf 140203773386943) (lf 1116976278525345816)) (node (node (lf 56628540153895) (lf 1026930672914759752) (lf 56628540153895) (lf 56628540153895)) (node (lf 14967054535) (lf 104465953325118) (lf 14967054535) (lf 14967054535)) (lf 3375413) (lf 139646433067048))) (node (node (node (lf 2483134469) (lf 9371999926323713490988) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 972852292208558088) (lf 29140480991253) (lf 29140480991253)) (lf 16040911047) (lf 3391859)) (node (node (lf 3288473609) (lf 136351656640566) (lf 3288473609) (lf 3288473609)) (node (lf 5033746499) (lf 8191210129628363997196) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 774702701744554008)) (node (node (lf 2214846491) (lf 16643981396) (lf 2214846491) (lf 2214846491)) (node (lf 128656686538890) (lf 7231979450987862016036) (lf 128656686538890) (lf 128656686538890)) (lf 3211529) (lf 94564040146984)) (node (node (lf 1400875) (lf 1144024264971386952) (lf 1400875) (lf 1400875)) (node (lf 53332287332377) (lf 972888582535184458) (lf 53332287332377) (lf 53332287332377)) (lf 3440961) (lf 1035953265466703912))) (node (node (node (lf 1122313) (lf 16643981364) (lf 1122313) (lf 1122313)) (node (lf 12819308727) (lf 891813890416492552) (lf 12819308727) (lf 12819308727)) (lf 61030076604459) (lf 3473789)) (node (node (lf 1728659) (lf 100062001266742) (lf 1728659) (lf 1728659)) (node (lf 55531042054213) (lf 7231979442191768993812) (lf 55531042054213) (lf 55531042054213)) (lf 8121147447) (lf 83569326587928)) (node (node (lf 10625756967207516225552) (lf 136354877866086) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5302214727) (lf 855785095410728998) (lf 5302214727) (lf 5302214727)) (lf 3178773) (lf 100060658843688)) (node (node (lf 11068532859376786243596) (lf 139646433181772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12765696388194831515674) (lf 891820483728162884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342667) (lf 1144008871808237612))) (node (node (node (lf 1155211) (lf 5637767220) (lf 1155211) (lf 1155211)) (node (lf 1116998273120780440) (lf 8781623031379431981064) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7315693613) (lf 136348770959400)) (node (node (lf 1499289) (lf 9372062982216054931510) (lf 1499289) (lf 1499289)) (node (lf 13893181639) (lf 1071946878649925664) (lf 13893181639) (lf 13893181639)) (lf 206716307144792) (lf 864774697379168280)) (node (node (lf 29140078370853) (lf 105559156752448) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396576851988690042896) (lf 7969903260431649685546) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211559) (lf 17046683688)) (node (node (lf 4228243499) (lf 139646433230932) (lf 4228243499) (lf 4228243499)) (lf 1585320401054597152) (lf 3391835) (lf 8633941012189639344172)))) (node (node (node (node (lf 1335435) (lf 94564443177004) (lf 1335435) (lf 1335435)) (node (lf 12953460911) (lf 9150621013826612281444) (lf 12953460911) (lf 12953460911)) (lf 15369789605) (lf 3424615)) (node (node (lf 1302667) (lf 139646433230900) (lf 1302667) (lf 1302667)) (node (lf 175926223028272) (lf 828755799320117260) (lf 175926223028272) (lf 175926223028272)) (lf 9372022478413690945710) (lf 16643981323)) (node (node (lf 119309428007061) (lf 737356) (lf 119309428007061) (lf 119309428007061)) (node (lf 119310502125705) (lf 828755800930730020) (lf 119310502125705) (lf 119310502125705)) (lf 1148553160883421374) (lf 1053925882802733080)) (node (node (lf 88859811120685952419553286) (lf 1144024264971223112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 2023641) (lf 891820490707484740) (lf 2023641) (lf 2023641)) (lf 3506485) (lf 136347495596072))) (node (node (node (lf 10000343173) (lf 100061195714612) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461588500) (lf 7305649318299359805448) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15503777959) (lf 3408249)) (node (node (lf 5436219409) (lf 8412580088802280210486) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 7305649324896429572116) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 900803493189976088)) (node (node (lf 6375596059) (lf 15704342618) (lf 6375596059) (lf 6375596059)) (node (lf 59928820162635) (lf 7305793448880598712356) (lf 59928820162635) (lf 59928820162635)) (lf 3326217) (lf 100059182432296)) (node (node (lf 129204361732267) (lf 9150620998433449492552) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769417) (lf 999917876880851032) (lf 66526963769417) (lf 66526963769417)) (lf 3227973) (lf 1117021358502264872))) (node (node (node (lf 79791760605864921497911300) (lf 105558753935412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819292339) (lf 1071957875511640072) (lf 12819292339) (lf 12819292339)) (lf 131407411962027) (lf 3383707)) (node (node (lf 46730922074131) (lf 1116992771199762486) (lf 46730922074131) (lf 46730922074131)) (node (lf 125357748953282) (lf 909808493958610964) (lf 125357748953282) (lf 125357748953282)) (lf 17114800375) (lf 819738701105381400)) (node (node (lf 2885984291) (lf 900825483691229248) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 101166210482214) (lf 7449731143) (lf 7449731143)) (lf 3162395) (lf 1035927976698888232)) (node (node (lf 97318390243469) (lf 1053967664244621388) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825498701855) (lf 972885277557784644) (lf 69825498701855) (lf 69825498701855)) (lf 3211601) (lf 8633895976193365557292))) (node (node (node (lf 1155085) (lf 136347495530548) (lf 1155085) (lf 1155085)) (node (lf 11732417495893667069982) (lf 6124985642184786214924) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 69826438291535) (lf 94567328809004)) (node (node (lf 100066162573458) (lf 12885639232) (lf 100066162573458) (lf 100066162573458)) (node (lf 44535120453701) (lf 104465953177632) (lf 44535120453701) (lf 44535120453701)) (lf 1040507) (lf 8412616101106624823320)) (node (node (lf 55528894275589) (lf 1116998268757901376) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107603027) (lf 855785096081817648) (lf 6107603027) (lf 6107603027)) (lf 3408169) (lf 105559559241768)) (node (node (lf 7449600047) (lf 1053968763756265556) (lf 7449600047) (lf 7449600047)) (lf 6778806339) (lf 3277151) (lf 8412616112101741101100))))))
set_option maxRecDepth 524288 in
private def p20777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16822c7c5bb0b1d160e2dd85828abb16ec2ae460b8c1a182a2fdc60d0bf517c630685f08ba318342e846298c6618a2310c6330c41176e31985da8b9f18cc2e746178c66185a293c65f0a4d189632f86248b6316c431846038b62180a2f3c5b10bcd17062d885c08c03180431745ff8c5a17fa2b6c62d0ad916f632685bc8ae319342b845078cb6141a32ac6590a0d194632885068c73195c28346358caa141a25cc6390971149e31a84b88027149c00945238a46004a02dc0b500a2016a60fc05318ad162609b858897ff01ec60f433580fa0cd2046c07701190ce603e8338839701ec0e541c380f6070a0e2c07b0389071e03d81c697e301ec5f841c980f607225fac04117fd157e05d813702062fd429a864b0abe1622649c03d1925016e657805a8b1301c4675456587e20c4466b412780e604f42b2812682a702ec0a94565837a16242b245d78b62175a60cc0411831329601f8ca4993f01bc05881d5006e02022bdc013193e15ea678c17b17dd33be21c81a499db006c17d4bf3887e06922c3c5870379154603d8bf28a67010403443d187a214ca04ac551012933ae065812699d30c840344153853a054a2e3c2b70a49153e04a854f0c76171c6634ce798da14d2294c05100ea14a4665419f833e025262bc1f518ad339608481548bab19342ea4ce380f60804054433780fa0cda2a5c051012a152c325853500be001465b4ce1844a02a266fc0950a96153c325863b0a6a171c02e800705dd0cee03e833a8b87170c32585dd06f5337623e892499b7080c0544cd9861a0dd266bc06102b3323c0ac4cd5820203fa669c24105313346300862f090d333e080824101fd332e1a78051056e332a666c05119970c1c1784cc98152089404481e8998b331404a4cc780a20c1c1794cc58a9e14e402f45558aaa0252661c1130799330622b833297f70fbc5fd4cbf8a72178265ec54b012932ee22181889973073410c4cb7831e067231bc6530c6e12e265ac051035a00c402d421b853a086a63cc3ef06f5067e63c819e8b5b18b42d64c67812a319c0ac458b8c02162a637c07b18dd09fe09e807104fd16fe31d85be8b9b06240c6816503c916be2d885cc84ff09fc09385af0c02159a659c04703ba32c60b281868a9b153404a4bfb812a0dec5fd854a995f323c0a94cad84460792655c051015a020402e8ca98a7215120dcc073037130ee2648c3a994f085c15145898c5a1622652c10f00c9328e2f385b10a91151e2c586010a8d328632085b6993f18042934c9d8406068a64dc4f31933141c31f86530ca116062ce86330b0113d6264837f077a13d2297c52f0be1325e1018c4e9877134c27945f78ca617da320c6430c81154e2a980948bd7194c2f5465d8cbe197461d4c9584da0a42635c14904ae03fa2c3c09518d6161a2c2c64b0b09324e0608064982f010460b4c41807a3102648c161084e06822bcc63b0af1323e2b585398c7614e25fac053035e2fd2646c03f182d322e052829897eb00bc02d45438c9a150a2c8c591043114ce25c850717ea18d2288c5330a2131fe26485331875316e25c8c5b0c2131ee326858698f331ec2bc457580a631fa295c137012a020c2a5864b0a8114a62e680950a561552290c5750af6148429485350b9631e2644c54f012931e663c805e990f0acc04a82f10a9e321631d85c699070fa41d74c818af618042e54c7f82c2067263ec03f00c931ee31d854e8b2b14a42ca4c79800e0bc263bc44900d1315602d809518aa14d263ac62d0ac931ce08a806498bb31742ba4c718c9615d2637c165039531b632585c28a4b02542a785250b8e0bba2b0c0950ac231ae326854c98d315a40aa4c6798aa15a2632c0990451318e12b829898c3033407f4c5f8236019262ec64b0a69316e32f8634980b01f46024c598a5215ea0c7c57b012a14a42a94189831200640c7412b80f204aa62bc161033504ae069812a8b2302542c88c558c96152a629c1490531314604c809b0531313e0b181a2989b083c625c163034931260628c47808601a2622c4d3186e143a621c01b004e061a620c0c100d130fe26c850f0a671974299864f8c9e141a5f6c07902550a4e2698bec85230a4c05182908b57124c28d45318a6216aa61ec16d02de131a27ac38b0be213d4297c52f0c8d30de32e8533186d30ee2698c2a987318fc2ccc6530b3114b6320852d0b6e0a7a61bc63d09e130d610a829e84d7138c13584fc9867301c0144c3189b61442617c14f054116ce2d985a38cbe168a616c3f30bd6194c3034c2b89fe14422cdc59b054214b42db4c298cba197c2cb4c098476141c604859a984f08b40cb82488bdb190c2f64c2589be146a2fac65f0be9308e321859a9843089c10f80a8983f082c0e1460987e619043218608983b136c13e82489837005c01282e0983303140324c17865201aa5fcc2c517f1305603e8363058a0cea609c2190aea192c2c84c1186c6303e17d84310876131a606c4cb0836302e28386151813190c32a4c0782ce05a42634c0586ca0cea601c36d015117f632585fc9803137c27e4bff818a01a25fec32700d12fee32585dc97f301f41b1833497ef141c14f86510ca616d25fac65f0c9d2fce10681c697e305ac0e14bef899213cc20a863f0c27194c3094bed89e6143c31e8beb8cbe19725f4c4c909ae13d2278c4c909e1) (ReplayFast.packedGroup 6 0x6726e9c2b306020bba6e8c1fd0339373e1ba8c91992217826e6c03d0182019a192c0430649372e1b582fa9b930afc19a4dc789d2146a6e2cc3d0345370e1e781288b1b07d40d041bb837616342d884828cdf19bc2414dc1898e0d9c22e82cd0675007e0d2801f015136fe31f8613082536f624984e50a3136b623a8dac9b7700fc0354db987fa104a6d0c4a9095636826dbc4e9050a14726d6c2d508250d2e31c85db069536ae27683ae9b530f6c1e946979752297c1818bb28d0f29145ac830316b51a165a78b5d08ae2d92340ccad0cfb1a0435084c90d0e19f43428da91b5618fa340c67d0d0e19ec00a801f0d02111c34d844d0d2e062c3358179032e2c6a2d5c4e50b552a7e0ea8a9e9b3b0d045d1468382f2106a340c0a1003e068a25cc4b90cff17c41c4467b9b3a1a846d68cad0cf6135c341867f076a13c431f85eb00ee01e409980dd1b461a026dac077002a01ec00f818d03cd36ce20a8db18c2e16726d7c22d047536b66ce86a10d0e36a431f8685099236ae30686938a061a4a6d4c4d709e51a1603e807b08e611dc34e8cf50d2d19be30085528cd319a40bb817d0cdd19a633481790d09369e1fe84149b3b09bc6ce4da5876e368e1bf838a9b430e2c6cfc23b0be716842f94d9d80ee007400a807901da04ca6cdc015003e061a217c42f098d366631c86170825365e00a801f0319364e6c984f2995b01dc03d8cac9b2b01f403d8d069b1316846c44d938a6219226c8c3db07a9363e27084fc9b1b088c1574d539aa60e226c5c4e1079613f26c4c64909e5361e104816b034936161018c4a9b07012404647858f321e3416a8784987f13fc239847d187d36060b88173098d346615e8d1897cb109c1794be180ea0d642e94b1787d60f82587cb1707d60fc45874b1797c20fbc5864b15962e2f941f78b14962f0fac1f88b169aff2e941868bb89afb08040ec8d7b82ca070a32ec65d0c7935e61a0833d15112f6e16a832f17b535de15b83570612349e69382ee9aeb09c427e424f86d61462123c2470956093a6b9c02d0682020a6b8c04b01d932ae01d8caa9adf115c2424d6d80f6082c0544d6b88ce30526b4c55901d1036606c8bec9acf013c210818c9acb013c0144d6383da057c0e781ba9ac3029c04e81a5003201a2313c3630c4d357e105828e9847308c2db4d5d97d614326adc3fb0829189e16282fa85d3185431342df85be006c1744d598092355e15f82e09aab08b42d082389aa717c432a4d5187b60fd26a7c5eb0c26104c25983889a9b0f642864d4b845a09f41254d498bf219042794d47880a11926a2c60707e5350e2f8864709e1350626984f09a7f082c14a4d3d8c7e13c2670c21d19c134ee24c80a8994332841504d39891a146a0e2c165038934de64c84f09a6b0dfc1eb4d3389ce147a005c0530b96321462c8c8900160672698c017030d34be025818c9a5b150c2e24ce785e2339c02f4d2b88161192694c03306060bc4693cce700b93496273851a97fb03140218bfc9a4703fc1cc81229a4302cc01c834701090b262748518858f0b2416384c68b0f01cc0fb85869a3f0b0c170412782c2049a68ec4970a31346e1bf83d298bb057465a8c5d0335342e0628d0a9a330c6417d4d1786a6174a68ac1490151344e016830d068e0174654cca901053446188805d0a7e179c1bd4d0f829603fa686c49b0a31317e0628c5e9a170454635801700c934260a48205054a095c1474d07891a11a262fc03f18bd341610382289a0705341474d01829a300a67fc3f106e933f615982ee99f7123c0544cf9884a0bea67bc2c305c9300e1098c0299eb10142354cf38ab21512675c41f098d151e01680ad0a8d33661a38082864b0c940354cd7847216642da829e999b0fc40aa4cc1889a062265bc5d30aaa14d42d78cb6997b14ec2b68154996f017c657c00705dd31a605e8c6899570e1c0744c6987e2174c6344c8199020a3a648c53900bd3206109851898ff139c28c4c79857a315e18c82e4988b17741ba4419981610622fac5f507a5016e09b802f00b5151e0408547037530c628385b905410b0e16182c1098d30462d185968cbf195430583f28cb70dfc16983888cb33204178456580a2159232bc053196d067e029819e8a2313fc288452b815e14aa294c3570a51148602a85208ca70b14608412783ee049a328c0b919b119361a98c78843707c410d464b80ea3302321c055192118ee27f8c7e8c6701bc655429389fe0a4a318c351199918be27f8c448c5b13fc618405f80a2017a02ec05100b90186028806088b7140422d44598a0211621e9c50307a5105e26584168833132c20c419b80a6066a042c06f010906ee03981ba825301c409442f180aa0bc2040c06f01010cc603a833085df015417742f580aa0bd2179c05505e5068602981a0833b014c0ce408380de020a043c06f010d08f6267823c8477133c11d423f899e08fa1c7c4cd071d0e36266838c871713341c54239899e08e20dec07303790cce03a833289e71324279450d89fe14321ebc50307ad0f5628183d489ef132427b4389899a0e22287c4ff0a1d106e265841a8827132c20944158996105230fc6430c3d169e32185a68c2b190c30a460d8ca619422ecc6530bb1148e31d85228ae718ec2b945598c7615622e9c64b197916ee32585d28b7316ec2dc45a18b76)) (q (ReplayFast.packedGroup 6 0x21f64e4847310091f4e6aa887d0fa536461698eb287ab0dfc1ea4a0b803225ae01382e092c7258c169896a93b3382c40348238a02282a403c82308e211cc403482986fe3642404c82908e211cc404482993b211e441449b5936a1c0a255c4b70956398a4dac3b7077626d271fc8ed0766231a706c22d09ae0922390c72112f1302610b829e940b28141bf89f497ab2f54439889d0766222a5eacbd51c7e0efc4354bd590da0ee44424721877e258238bc8d707722312381c7210e060ecc38b4b0b89a6135c26a88f4914b009c00d84071c19224e45283db112521f623c887c941328245e883f1161528261f683eb160d27a65848bcf07de2f524f3c4cf1811274e2818501141120de41b847108e6204241bc83708f227a241ac83508e211cc4074835906a11e44f34823904611e44e94ee3845608e2770c1770471378e73d827d1bc5282e27f850314153b7e26b8e8c9d67140c7594edd98763b6e5f7863f096a33ca76cc4ab1ab93b5e23a86549b5336a427b4ed59b62356a39cc17d02f61ce2769c8e5131209f45064ed182fa05ec39d4ecf89923262766c37307e53b2e0be87369d93132469b47ad82ee1eb2763c27d0cb920be267882e9d8b09f45fb4ec3866e0ce41b38e5d05993b06267860c8a5b14b42794ebf8c12350266bc27d19ad3af623b860c8cff19fc30c473182fa05ec3984ebb981636e21c5c0e307153ae61d982d707113ade30a85b69d6b11f426c850c9d670dfc6a94dfb845a37ea758c0e31b413abe1da88e69d5b35746ad479982ee1e621c7cd9f071d3a4e74986189d5705ec39e4ea9845a13742934ea789aa210a44dc3b5113530d613d8c349d4b05ec39a4ea389fe134c7464d53899a354a750c4df0a313a7e26a84f29d3b11ec2514c9b8992326a74dc0c504513a660be8e97845a08e2405c46f10150b36013801b0599355623984710f95277e31a86151c2d20be6aa8506901b20bc23b8475101920be417847913bd202e239847110153a5606e8da0859b0b3415f8e0c9ca7108c22782e09b4336847294e938be20e3a748c36709453a3e23a8e149d1b133c69b4e8b979e2f2c17f8bc69d1314041fe846f1d0f302c20a4e859b5213c2741c4c909962282650c27d19413a06012801b01d939fe071823a9cfb038c27a4e7b89b609f42874e798be2186261ccc39187539de10681cb004e0cea730ce610cc539d61da83b91365394e278863f0b3217ac7294e73896e0e2a738c2d1084537b66f684f69cb713fc72d4df38c7e13da6d4cdf30c7d35261bf8da909a63522737c383098d39b61d78e6b81e20f32734cd4f0c7d399e1d883ae9aff35fc52d4e65844207a2731cd43071132866508be89cc3190461d4e5f899213344454e5d8446128a72dc60d0c7e30ea56ac3b3076a270255dcad115760fbc56a45f3871e17cc11f4e5982d608240e54e5789be147272ac94708fa2532729c38b096e08ea728c4ff09a634da64ccc9909ed38fe1d983b510e5373e05c8dce9a47052c6914587827a161a2b2c0b90ac938de05c8e369c5b0d9c7164081817602026ebc0b91bad339605a8ce4962f0d4c58b4c03829a0362140c1f7050114a605c8528810b01dc6014037806e02126e1c13f1b852f961af8be499b302cc66c4d138166344a02dc10300b506e60fb81b88c9b02f4326421b8176086a325c35b0c95190e0fc86428c6700b4319429389920a4a719c16d1c7d013e0278e329c53051c7144e4f84fa18b2726c0c519d1388e2198e229c9709bc6c54bf184122fc2290c4270a4139261b68e47841a02a2722c2851b8d390e0bc84771ab5390610181a89a4f008c00b818c99bf337c001800d1a4d38fe12981a69c7b058c0d34e3b8ba6339e00682ee8a43339c2904e3986da053428b83e88b1b05842c6478385b20b5c3c14c038182300a71bc31107e20dea71ac15d03f6066a719c1d91c6310840b2818a986f134c61b4e2f886e372a716c4610675036e06d8bec9c57051409542c9852a0b241474e2986ca0fa2713c0d318d538960a482969c4712ec2608c3d040606922b8c5710aed38861858347007202cc1a882b31ba6171464285bd0bc20b6c1db83749c3f0acc1a88d210a8a387664282ee9c37010c19380669c3303146ec4e1788ea104a70ac4d507f636fc2794e1388ea2fba6e8c4271ba138461bf83889c1f18fc705c37f1c1530de61b850c9bab05746ea425998b20672128c25904a2131a706c1870845382e2f583889c1304ec0aa408183aa0202703c035015e020a074c035015e03a2042c1d5010938162aa85e706f1380e0ae819a8a5f14bc27b4e0182c2195a6ffcdb1083515d60fa857498bb06b462e465d8cba30ea6eac1ab1ba937f65818307160132f60d68b30996b32f465a4dfb89e2149c31e4df987fa11bc20a452b80e214aa6fbc3fb082537d65a481ad16dd37ce2cc823e9be30c0c5d14b8196b206bc5c04def89a614326f6c63f19e7166411c40e9810633cc0744deb973e295a673c011000a339a341c4770d052e7e183830d173d37a629a8c6d05dd34b669680829bcf038c1c74cd7845a335a694c2b31a5129460d581ad14a135766d882388c0b35743024de584fa18b46f1c29f0b7219926f0c1d90451377e0d781ad1645377632b8ddb80220bd26ecc32900d9375e29d85c9060e0bbc003805c9bab07bc32b45218a42) (q (ReplayFast.packedGroup 6 0x263c4c483f281e703cc09149db9436276c1978a069553076c02486c50945275e61b890708fa24124e6cc3b0cba18f413e8beb116a3ad4459498f9caa25224c4c4ff09a63b244c4837308e2245a4c4ccdd124d25ae4ad847d12ad21f65de850b172d0d2e23884cd06e60d2a3e0c47110f91ef602486c51ab2351a3d5c1b10356291218ac37306291b160688b9b041a25ac0e540d1889e034227ac7c10f421ef43d587530d8a038c26a84f492cb13b41c18233098d034622680d0913b2e8428645bb876624621ebc3b9076a244209ac989131d0346247848b0abe11840e081bf08f6101422a81cd09420694068813503d205d421089cd07ae1c844db8bd50b7625942768293187609ec31f82670b323b8a2ddc9f713ae24a21ebc9cd08f622741eb89f7186e2ab45c28bb701620d141ac82b50b75273613c896381ee09ca44ecab917be2e445ee80b106820d3c2dd82b1056e372c5ec487590ea2ba21ebcd9f129904d6250807b01120774620813108460b4405483d708f603cc091814b026a1c8407e896502922e1c78b8a08826b03cc09a889c87af04d407983d7136e22765c28ad316c22c145df8b3314b62ee408180bb07de32d21ebc3d907ab26dc4bf40f384f203cc13940d18abe06fc250848f00f611ec1d883cd139a07a40ba83d701a20f544fb472b913a22541ed872a87ab0f341d88c371a8218f45f580f7155204941ea8ba110c623f44b183db1e112e8673d88af09570f6c45640d181ee03421eac3d5095627de49b892905a62462255cded10962124169884687ab12ac49b894b12820f6c1ea44ab9a8218fc2f58ded1096384442643d7879a12ac4fb892b07ae2ba64e182d314050f5e1d884f70c7e17dc4958875096e250c554812507ae0d1419e8aaa95532aa407a80a89553031c08e813293ef04641e64875925637b477e82d310e9275e5548d9d174112ae1d8895d0d9612ac49c46cb89ee1b2c7078efc939b123c2af81bf00f6022405489af81ea0f324bfc97f09ee270c5068a0313d6369450e497f8c7e191c2f5860b12fe38444d489cd1d9a27da4bfca0713ae26bc1f940d181a23c4a4b3c0f70799237e71f88de92cb0a4c13e8717076a22aa390c72112ce25fc1d9898e8e431c841dc83b512c926de4db89c314060ecc50e49b792720ee41da89b681a32ba47878661126e17ac0684f0f9cf622da574cf0f1a8126264c48ae89e273c4c4c488fd1a8218fc2f58e1111fd2aee5cc8b85053a2c124bbcabb07b61bdc0718976949f2d4c6ef8a4e9e3708d41614cdf80aa337a78cc04d01d93c5e13e88b69e2b24dc4a089291296369448c498993120f6c4c748e591ca234c46f88c71b4a23b2789ce6115d2263a788c5a70cc53c3e317863f0bd622ac70888ac81a338444a040cf819e034426345bb866216ec0434f0d97da04ca785c381059d229e45388a91dfe22aa784c22d115d3c0647c88ff11f6369447e4d9f923624ac77f8938985330a473d4bb1832e30722afc55f173712840f0455f888610840c18175080a11ac1b3807d065a12440d2844d089e128431381e5025e04c40448c41066a009416580a91a2a052c2af4ae992ea26244bf8da512cd225e6f68a1c8e571cac44b8e6110e6222c43f8da51129225e43a889711023694446472b913a30dc44f455f81fa101422a823504e6131c57484d1073e03d42af8f03170e1cac1ed88f793de26b477f89d48e5723dc5068a031b3e1caa5c3c8ed0f6628544fa8197136a2d822afcbd50abe3c025bac4fb17452ba65cd8bb117762d8c5748b75170e01541a880bf1e0f05842c34eff86e63bfa431c86310b6218442e885f07b63692782c7b3032e2852781c4f30c7e166474b88af115a22e46a488aa9e032d4c4298741032e20e22afca5b160a2d84573855f15a53bfe16983b317bd39867308dee9dfb37b444646cb9bda225a317c27d0c5d1b26044822103c90f161e283b9077a1b221e2c7fb078a1b2a380cefd07720ef43804efd934a0f1438a4237846e0e3277dcd0f075d0a5e04d8099052d2d1e5908b4708ae2d3222cc3fd08b13be6224887a9d4b09f414f458f82fa3a920ebc58f03ad1a0e16b86829def11cc72d427f819609fa77acc21055d279e06e89e69db33b6420a4e7d92f2260c73e86f89dbb179c2b74ecb89a611dc0be8edc9d770dfc6fd45bb8b7615026fdc4d71bf517d62fa86109cff08b473f4e7382fa39ca755c17b1d9539ce75587d6935f0dcc4d745ed876e038c31a89e70bda39ca302c60507e936ce7278c2998523a5a22dc3fd08b5369e2808eba8b1f163c30d46b982f21ae26aec17d0c1f35746d3455d8aba183a2fcc19708550f562fc83d4901b36cc11c480b90162032744c4cb1d11011602280ec8be7038c2f944b9880212e26cfc22d1b3d3bce071838e9de30f044d34eef877621b2776c47b07b23a82775c20d1a493ba62648e508bb70ecc2ed4da585a60dcc1d98c2d1c2117e62fc85ed1c21367e0718d9f1b493b9e1698d529dcb13fc2808a249d6308b44f34e63900e3942705c3bd1d6135562fb88289a8b0f6428e424b845a092a6a1c8091cb5176e1bf82d306e6176c708832f0bd6224c6a2487d86fe0cbc1d985db85a60dcc1c483490bb617ba3efc4d710f91f663ec847908e21f7a3ecc8d108e61f6243ecd431c21182630484f0903721f423c84711035) (ReplayFast.packedGroup 6 0x1cce41b88230e6520764078825103a25fc45345cf8f3e173c3df49678fa63942436c8091ca11f6613488a50232259c43687d891ef2bb45338b6d1612016c56e480395ca29345a88afb158e016e0d6805a8fb3208c45289770fb21f4c64c88568fb322943ec8835112e23dc407881d1b22200a3ecc823149e206c4038ebb0fb125de4048a4f1057225c4154967914a049c436c9b70f1621b447b88c387b63c52436c3b517351e2e4048e5b1295049e5908b1d168e2b0457081271679094622180f310da1e2c1118d8d0556107c461825104e9230e46189079b1a09a4629465b8bd624e44a1891b0cb624aa461c2131cb91e2e023818708121e2a436c44301e613043c58d8d088613043c58223055621b412b827490eb0b2c19a478b9966011c0c3808d004e030c251878b08d626d2436c04700ee09a4436808d03060e0443a486d81360264061829905551a5e202855e86df21f41b78697059e216a1b7c50b06de294c5cf886c8e2f1c5c1df88c291cb04d4769827d11da0f6c47248a79b4a200a2cdc59b047122962678e5e913b083c0d248938426127a3dec36905f51cae5be850b16f51b2e1eb870289a3165c2d085a30c9230ec46f80f989b6352a079c0f3008e1ef407c8443011a12ae0618b0a81e71ef425c889301e6108c3de84d101f2110c25d84c118821cac10a80c3094208a471180a3014e08141f482fb1cce029c17d84ab079a259c08c810113ae21f43658b9d17423c5a365c3530a162bfc5c98b57172a294c05e86ca8e57128c23d8dcb113a0db4395489d88f6127c05183e90e57399c411889d106a1cac267864f17d6269c787489d934e0b3a449c7bd01f2218e4db8823106e3b3c4ae47bd89a203e407984050846011c380878b811a027419a4701880a351c23581651551134607c80f311490c4e77b8700859f134c44e8c3a824f032c09341df9bfa28c207cc1df08120b3c04580f301f21c8418989b70762101420484bb0982022c2218077005212ac0e5841f076230ec32485b903c2085475280fb114e1c5a255c0a3014e0bec64140f983be107c16781df080a102425d84c10116022422184ab03c208742508e23026201dc26880f90f7a04d207cc33909a603e4431802901f603c413989891cfa0f644bb40f993120f6401480f901f638941ce82730f162e82268cc4100ee00a407883cd09a112ae04580770396028c053802907d20bec73641df81e6108c0ee855f030605d4167808b0886077c4db889306262f54390807709550c4e03b8312895730ec31f85991d2e08e455c8f0909562732449cbd500ee08ac11c85a10c9230ec189c70301e200a20efc0f3084607742af8183059e0c4c0ef434b977e142c5e041df83be022c03b84b9069621d61c180288f7b00a407d829104e63c5c7358b98869701dc26384ed052209cc55d8e6b00510c4e079842303ba157c0c18175059e022c221807f04560d2c1758312869701fc115834b097201dc3de8231052209cc78b89f717251ef625f84c513120f647368028875b0eb426345bb9d2e30446a542cf859e101c079842303ba157c0ef85ba8f17142c5cc46cb884e34a22ddc5bb1e160eb416342cf880e03cc21181dd0abe077c0ba8443059e16ee7488336859f08ac262807f059e0bac2dd45cf8f521e2c3e087948b770c4c4db8bd5047216843248c3b0b750c4e1a5831312d637b44c4898f06df224c1ed847d11210c4e18989f706de173a25cc8fd11f2240447f89070f8223ea189c8230626173c50c872b142a27d450284cf09b212e22e7cded109d0c4e1b7872b04721ef42ce85cf06260dcc494436f986e37b41ed884c86970dbc49588750d960d2a461c8c3118a0ed446349a792ce36aa4cec13102451ece3c587b306e61e52079c44301e51ef64d389c1133a1ef44d64ba189a613c444ec63d17d62272296c52d0ea92b560e48aa91a8d1eae3d58a3b1bbe2c6a4dfc3b315aa30fc4df45bb926e16ec4a543d787ae24bc5cdc3bf12192e1e04d809905292c2e4da84a295d32e1459981cf16e5225e42b81770ee903ce0798049112e030c0464ab9805213b47374aa988d612440e147fb8ffa0ed43fd48979ab2225a527c4c90e672c2c69b46c5860e1cca118c2310d89225e44b84a29437095426349db900620ac1d9881c912f03cc44b8049011a26d604d809d093d225e20e80f31a8e11ac2488896878b0f14381497f90560f6c41248978386009c02482e08f571eac52740f3884203ca2afc55f08cd1ef62388eb28d8b08cc014452d84fa1d8a27ac21103490dbe44b889e869728944e18ee50696280a079cd5901e503e61b780f901510b060a7837307ed03ce07987bd00921b1402482e1004e310409784a3042a08740d282c089a309e427a83d596c22ccc0d68a5a85830f3416082bd05a20f544da83d91b560ebc148827709a225fc43e87210e060fac296827d0e2d26d61e682bd13ae13b4161825504be25fc5ea84cf135e1c0e4da87031de227d24d7ce610e02396c23e8471124925fe5dc8bb716c22e645d78a5b17822b9c0fe8427027a14a21eac3cd136e25fc1ec8dab04ee2ee45db8b0507de276a079caa903c2087410a87bd00921b14098804905c20af40448c4100ee0f541ec836f015226bc07943d585a20f5407b89d7940e1c844eb8134940f27346f288e4931330ec61b86470c16)))) (q (q (ReplayFast.packedGroup 6 0x11bc22c445b88de116a38bc46f1b7102160a68084806f02c401b470189fe197234bc4cf1d050f4628183d08cb3109c32c8dd08cb70c34019805c8abf0104619454789963af225cc03f00cd12ae02682e0892f125c69d449585120a1c05443c59cea26941df89f286df0f6c316433981123992167c04300d50876024804d0265051e2338bf1088104d6060808c824b18fc4ec881a81eb1c5c46f40f3967a0f145a6405b8886016a068c48b092a072a02dc0f501a209e409281cd00b6051c0c2818300d6087443181d91b0a04d41e684a10d9603ca09ac339066e00946b88134843b157c0a3c82918363c6409a8dc910e504d60528f0c81e72dcc5db8b61155a296c5e081f502c2115c2a340d180b6049407981e903ca059407a886301a2128a079c21d01ea1c0409281d90d2e2fd40a3805b0202258c07b84a101e604d414888e506de2e720a3c42101ea049402d841d104a20744018147057e1e2a10ec83701ea0404092805b0e02060c32d882b043a200c4318bf5084203dc09280f51006016c14882cf06df11ec10a8a0707b221f428584ab0971087607a81750cb6134c41581250306016c196862710fe0ce44318337057e0e0410e8bf5014a0d9c1b28295134e3c0c1b789cc90ff03d4092855f880a157c0688d7d09451c0609280f500b61c04439c803103a21b620488248e03049402d8829057e0cd438082e08cb726dc32d486383ca072c10684a2906f03d44b1482b920223fc1ed8f009053079c0f48423043a102420281ca8cb7196c6f9481d83ce07a410e81ca900703446a3478b866a1c06052878a8cbb140c4a145db88f211cc49345cf8916119a295c47908e625ca268cb71153e2c7a25ccb93174e142c5d444ab954e344c529448f80fa19720a3c1471ca50f162858b4a8627025c050822884a32074133423d8402071a097c0a7091d049e10081c2824b04944528127047a110c0974127914a04942218127025f218c2e788a5062604bc4c4850b04a104be41a893713ee3acc4a04127824e04bc1e2434b96fe2a9c0ea8b2a8147028c632412586961cac401817501ea016c43184b90956026409244ab90c612e439581750452028c092cbed026603746b880f7024a2f54268823e8697229407a844309561c0443188290bb614ac1a583d91e2a26bc4c4452b888603d4255821501ee14aa1a5c3cd10c61b2c1a5482981ea085422184ab0a56207607b82788f17005c0758f0c8e0326d4682452b8bb6218c47289d70972142c16744ab880a108c2508d4708ce0afc1008335091f027411442cd8072336213fc165039109461668d42847b1c040978127891e3a446a340f5824e016c07a81850446060c6c681e50556082c0e5823d04ea01ac1418e5d091e031c6b6423d84460794155820b120d03d613f86cb04fe26dc093805b047a0aa4157821f01e908f65ea872b114a09a411e88df045a14ac155827b0e6604cc0758cb104a2110c255452b89fe200c3c5883513cd08f61348bd50e5605d429582ab047a0374404c733026514ae40188a50a55201e0a180d301fd200e6be84050942119a399c14517d909fe093805b114a1cac4018d7101d632c412884430e660aa413d827e8e67229413481250e6603ca092c8a50249200e093872b00b61e2e099814317d91cae0118d30847b1c5c1168c390479197615f80288a5714ac6a142cd986e0f6c4038e5a828f0afc211412780b6049c2218147055209ec16683c50bb722942ed89b709571e2c25589db118626fc4f745db914a09fe13f8313914a200c452865d06250f164148d46828f016c0938443059a051c4db85db105212841e282aa8bb7049c16688a51a8e173e3c5852b914a0c4c255c3b51036396a0a3c05b024e0b344528147095620a413f44ab824e0b344528d4704ff208c41b8c9901e7280c0798a1c828f12ac0a384a104ae0aaa0a3c4ab00b6049c16684431a8e051c4a58809114a39420a3c269079a22940a38835103a173c13f817712d62d3213fc88b10fe22542ed8872828f09a4120829b0cba09ec13f82ab044e087c395806d038e2de40a38a4d16fa2bec5508b77069e2b94028802d03fe0d04295465d8cba0f6c731472b8536087c15281c70e55051e0a3812a8e5727a413f872a8957016c09382cd088612ac41484a10556224c1098c8a9053101455488258032009c72944ab80b6049c16688a51a8e04964018313114a12ac728812510361f4c74a8132900721b44a544ab914a0c4c61d8e510c7e206c6aa88068627230c4a042cd9d860b3420282511ca60cd400c80a703850946202846708d6123c097c2cd0669049e11181e882470ed437340f3944a270c4f587c11419016e079807704a2110c098812f00b601246ac82e1004e101c0918089044607843ec82ab0416351c2478d1482472b546c1846b0955016e22188a5053631042118407081210143ec812705520abc10f8e231006048c189805a90070f3407ac0f701ea0a6202dcad315ce2d8452d8b0500b62cca3ecc22303c20aac381c20b0395049e19c8c410392049c15284a3078b224c10980a518c5049e1fc88a505360aac2508e230fb209d41208127062726dc1e283130e05049e1e68127100623dc41188a5104a20dc64c895c904b229413f882b112e207213fc82310da259c61d863f0bee134c0fb8d371036201c6d0827f1051) (q (ReplayFast.packedGroup 6 0x30da61fca7b0276322405580688a9f02d4084805c83f332441838d0b06be01540fc80730ba614d4662854f084e29fc6c28a7d006230fc02f454f80e607e41af80551a16153a662c0551a1615542d78cc4990f0bfc6434d11873a2a42685c0bd14f5341668c8a8899ff0bfc67e4cf3822a01b266ec0bb14f533665408a7d1506078c0e7872e96f32de40324c4f84b6313a666c143026533162128cc6987f080c6c281a9187e29f2198c34f056a0cc265aca7b017a0ca41938a9115122cac659c3510bc232146e94cb1858e0bea131c263150d08660f681cf04313266547835106a62edc5454c91827629ea5fdc35317f5320e22a81ca96ff010453e81ab16fe2a0a5bec32116f93196190843f1ac20bea631c01500fa025c5468069151e0c840508a8a98b703140544c53827207c42e94c4780e607dc6444c3f835a308e542825b14fd270e1618d648143048405e8055069e01d46118a83138602842f08c8902762a4c5958c3787322a42611c0bd069e2ff46bc8c37022e308a61cc4a1152930de5fe8d79017a0d3c70c8c23952225ac05085e0938707ac0f681ef03e62a0453f89c31529048617f8a8900860c1454882fd024201aa609c1ef06a2015405f809d06da0d9c5498a8d00ea29ec09d8c89190a071c17f830515122a440908e1a9823045c5484c09950606c405f81f31b0e08640e78a80980f0a945424a0386aa2a524acc50b162d228666d8ce314fe2dec54040b98172017a315c0bf06f5110621a8a7f02c618ac6428295084a069c165c25b15090a5618381bb86be0bca06dc1f90375034614a84610402034443a8a7f152a130425e80a506c60d9406d42958402034453f84c1097a280c052836706c60d9454a80db951611045498d1d084e0a54543850b12b103466c38a8f087e0b2c06880a5066903466c384bd1cb22a2c02a816b01a22a541aa8455084a301c06d8a8714f207fc03884830b62228453d4c0799c634fc4f38d1c98070adc15a8a8b15120c6c6234bf580e638025f8c1ab0cb329f45478435884e0d7c05f8bdd145e2a1421a8a9114f62cac18286590bc104860908a8497bb02fc0fe81af0a430c1c2904bbf88aa120a5dbc3a915252ea67138a84973b0d445ce862b190a0bc415989cd15112e760f98351090e14247148b9a8cb33214179464394f604dc09c8a791c562a1a03cc35f084e058403981fd00a6196417881ad0b9632142d78a7d18b214fc3218241174232245ce81011a52017453d8a89005604dc09d813914f22a4c543807901a60eac1d18c0718060b0c0144ba1816a29ea5cec807173729e409b8a7a96f72dfc1908b7b15152dfe0628b7d96f201b25bdcbfd1512031403981fd00a6109c1af82b314f62a146858115150e01b417e82f115422a3a5bcc11515092dde21382b306be0bd221ac121182d10be21a842e96eb0c647174b719812308c7704a73892e128a536ca7314da0c1c5ef4a7385fe0c0c5394adf8a022b7a408c47708ea2042458c903073709f4458439387360e4c2634b4d87420e9c61e4b4b86a62bfa56fc503127d0d165a58adf068a2a3a5a5c347067a2a325a3c0b919222392595c35107e20c141bd4b21856a2c2a58fcb0906ed2c2e19e88e508ae2c262ef85d50661239619e88e495ff02e46884afb8ada3822576cca306ed2b9e6c38d8503cd2b960fc8d6e95c309f44574ad58e861cc43c04ac788ea1fe2560c0c5024201b255cc0c500d92ab600c802705c919f603b807b03cd028664281c6813f028404f867d051d2a862d788a0953f0adc1ab82f494a7009c0128234949f01ec03e8cf4949b184c520ccf3096a105a483c475120d287e1d4832a9133135c6c48e96904f1d2c44c81790fa11eb62168a1f048d1ce639c87ad104d289625a8238943f14c43114a1d82f21f324fcc47713f1286662d8412833b07bc0ce4a158166071c1a08d2c941f0fec6cc4a0d8172196a503c46f1b4d27c61f28d1c8e2727c41e187128e3b0ed41de871c912b00ec44a45f989ba17e2502c1791bf1280e165833a93f305f448349f796ea2f7a4facd4f1a7927be5208309168527ae0bd890693d3139c1f3851c93cf0db41b28d2a8fbf0fbc0ab413587b637ba01ec03d02691f163f487c502f61cba2fac3b50fbd0ff61bf83fd05b2385c19785f48b9f102c2e740b183aa02c460945938b260862245c48b1a5514861af8520914304e405e8554908308340e5473b8f721d440be873a8fbb05dc0bc88a08f871f0c42081770fb91f0e0bd81790f852766018805c93af36040e149cd86ca37224e1c16b19dd26fe6c08bfe936b10cc26349af805a01724c7c027004a3c6a2e0c5c10a91262605e8ccc92ff28244f4497782d608240d140ed807e03b24b9ca0f13f20ed450f496b860a33fa1f9c36106aa0fca4b3c0530499258e10881a8920f241c2538ed8920f3b6c27948f7899e37ea472c34f06ed20961b283348c530ff430b8629104a105246fc223055516ee26d85ba9187014466248a7887e34620e3c357056e0bba0b9c1c7038605cc232489787da04ec672489585660c0443fc38705b521f6202846690e71234233486384f6351205bc0b700bd0a8e05f82a2906f0d7c0ae8658905739ec7888c1c904b116c0ba81b703c1206e2468d469007040413a457b82ba15ec71a4081806a02023c5c3511bad0a0609e828088b3) (ReplayFast.packedGroup 6 0x109c6ed8dd080cf00440698a7900e208cc00580a701ae0354012806705fa303a033c54b118610940198d04803b34740298cdd0022002c0698a7900e208cc2a9859518b20074543821b14f500761058a8102c237445d4401181a62e6a005ca7b027a2a5468e80d314f204dc005813d152a03c400e8ccd00ce02a405581a314fe014c03882330046154c300801117ea067a005c00b1516019c0698a7900e208cc012842505f60e741d482fd1a320c845488a9315122a3c0b78a2e8023034c53c813700e208cc00e8ccd00ce02a405581a314fe014c2aa85e700162a2c01285090022109417d83a905fa2a4c3268a8e8023068c53f80d314f201c4119801d199a019c05480ab01e2004409f8a86801704f454a80f1003a333403380a90156068c53f80d314f201c4119842706be29ec09b800b1bb9067e5408c83091104f66668011150e04f407d8298827f334c0cf413d803a333403380a90156004454381a314fe014c0698a7900e2035c06a8233004a142428a8517098e2a4c09f845d151a0d641e780950bfe0f8a078c01d199a019c05480ab00222a1c0d18a7f00a6034c53c807101ae0354119802501e22a2c60782fd06320c8418e8a89151e28bc5488033035e2a145418257054a0a5c53d81370a9e05bc29a8a930ba6145c50140f180222a1c0d18a7f01e2090c54a40f1804a034c06a80d700ce007466680a9034629fc21782b901560044543805314f201c4119813d098e099428b8a93027e02542aa85ff0bae03c422e8a8c84cb333414c8257150904f628a8265053103c609f82b7079e0ccc22a88930a120f8a033c011150e068c53f805301a629e40388233069a03c4033813d1516090c54a836d06ce0a04547424397e2090a09ec067034629fc078813d15020d3404e8011150e014c0698a7900e208cc1b4836306d62a4c5468a95027e0f3c2aa85d70c96300c51781af04872a146848a8280cf068c53f80f1027a2a040698a7900ce2a2c1b4836306d62a4c5468a95027e0f3c22b82430f4d019e54781a314fe03c409e8a81069a014c0698a7900e208cc0338a9506da0d9c140ca93151a04fc09085c680cf05841a680d314f208cc00b8dd1084e15f45fa85af027e019c54982b7048b0d94546413d8c860d340d18a7f00a6034c53c80710466154c2aa86010bae04f454a824506c62a2c2138bbf0046072a033c34d013a0bc431882fd060a28bc6088066848b034c53c807104660d340d18a7f00a615542eb813d0046072c121ca8d152a0d34038823300a615542eb85530c0211546a38243079e2a4c1b48a8b084e120a121c34d004a005c19982b7056a2a2c62b8a88827b0d34011836b06da0d9c5458a93151a0f3c15b89b48023034c53c80c900220aec63a813d06da0d9c5148a92827b004406b80d5085e004407880d314f2068c53f80d701aa009415c8725027a2a342938c04827b0094008872501e2034c53c8071046604f40d18a7f00a6035406b82b90aa6162c15d85ad18ea03240118a2708be072c24f8a810a12144c0b082810372131c2c38129048a090c1fc847307a1117e02984550756131c22f851e8e4b004407880d314f2068c53f802501aa035c15c82bb18ea032454987251453370c546472594f20cec293c05308aa118428fcf0715010ae615c8a9306ba0d645458a8d075b2d2c1d6440386a22a3a15dc0f101a629e409e81a314fe014c03882331932025215cca8f06a22ea20d0c353151d004600880f19a162a3a008ca9501a629e409e81a314fe014c0388233144e28a42018d1d0aa602546448c590bfe3214078851f1516109c5bb8be505ea2a2417e801105760ae432b81a1048a090c1678a850a4e28bc31e830900b213c454884fb0e49147e0698a79027a0ea41ce8a931522142c58b8a8e880713ac2128a9501a629e409e827b034629fc02980d701aa08cc01280170046131c205840303962a040b08b4d037206f40e68457151a34745fa818b14fa30140bc8a930a3e142c4aa4ba987522a2a5a6c071046631ec2a6835f06b62a2c60a8a8c83470b2c0d149b599060cca131c4eb1369068e01181a2846708cc0f58023034608cc5a68a9503fe098a090c307024228ba5a6c23303d6008c677423394fe07bc5418ccd003a07ac11981fb150e02a40fa8a8103fa2a5401181cb17fe117c1108965051d08ce53f81f5150207ec54381fd152a07ac0118ccd169a0a640e5823308be09947374b4d83fa2a540fa8a8103d6008c24d81ca961307ac1a983d9199a389c12b8c6b14f203541c1839d073e2a2c263830716122a341e781c70b9217fc1f1850905312c26635802504ae07ac5848a83054a38945a58ea104ed2d2e1b3845d88ba0cea584c1f303da2a547168a808727179c31542f386c634141798a2e85ef04fc0a08a79150e0bcc0808ba885e700cc1f58b4a82df01441f583531a16174c2ee8bf905e505b65a68a9302da05bc1c98a9107d62a540b58a81004e006417b82fb114e0bf45448d6b068b0d54546834505e6115c15a8b0885ef2a54540809d06c60bdc546846d08ae26cc0348a2e93670fac18889b29a5304ec5fd4d1d86aa2a3a662c35503fe322261fca87027229ea05bc1af016d0bce6858a8d068a0d3c1ba400d94fe05745458dd10afa15e42d7835f03fa109c0298b7705ea0bcc544800d008630fc5498a8f060a))) (q (ReplayFast.packedGroup 6 0x25645494079950605040338a8103ea2a3c68580a1145e014403c809381a2019c5408161150a2a0c0a08ccd012630fc10282a501521284114807d152a0734546845701b503460338a8103ea02845178a8f1a162a0c008814100a20d341b1836b151a2a54321807988ae01cc3374067814228bc0338a85035a29f45478d0b150600440288ccd19c60344027836906c60dac1528a8915262a3454a8a7b150e0c3403a81fd02722fea033ca8f1a162a0c0088141199a01e46718067069a0d8c1b58a7d151a2a540ae807503fa190c32b4079951e342c5418011028202845178051199a2a0403981f50aea15e462c816d00f202a41a686430aa501e6540807d0ce601e4546416d950201cc68580a1145e01441038205152a2a1c61f8cc480f310c421b846d152a115c33a4067951e2a0c00880a1145e3334671804f06c62a245468033061a2d1a008c011151605040508a2f199a2a3c685830706a201e45468ccb190a17840338a8100f6336c53f84a106ee2a546bc81fd03ce013c0d68a7c80cf2a2c0a080a1145e2a3c03c8a8d00ce29fc0fa86430a51019e0db8079151a00446668e2300ce336c2368a9508ae1a7203cc011199a01f466d8a7f151630842508a95151e028451781fd03ce06b453e80d1150207e45498307139a2a24159807881a308046f04011951605040508a2f034606f42508a95151e05b453f8e2315ce06e421e8449088608345468365152607e454080d10022131a106c0a1145e0c1c6858ccb190a178447282df151105b60e6834d014228bc0fe81e7035a29f40ec8a8103f205840b641e7814228bc6858520837b088c0d141b992ee325c0f341a38282128454a80a1145e2a3c1838d0b025e0d34028800b199a06e453f81a314fa2a141528a7b150e096c09c897719aa2a044ec8539188d06e60508a2f060e0d340fe8a85054a29ec54381390a522a341b28a930c9a142c66885e4834732ec6c2416d81b62a4c22b824482af0c1c05c4141951e05042508a9502ae29fc2138a8b084a05b43138a8d06b601d40fe80a1145e01440058ccd1a16068c1008ce304520da40ec8a9314fa06b40ae80311922322462a8579199e066a0d1cd0b09422a540ab8a7f084e2a2c212816d0c4e2a340508a2f1502115c0cf8a89057a1ef45498469136634420cfc35b061a2c820b6c15714fe128454a81fd199a2a3c0b68ce307522a04549807302dd05060ab8a7f084a3334250821f04462a5454781fd084e2a2c0a082fd063a0c645488a8902da338c0548a8100fa0d141f88a7a82db0da41b18a93151a01d40b741419a16333468e80a1145e01440b6862706d22a345498075180e2a1c28581410aaa16c42428ae508aa08f4540416f86322a2418e8a9105fa028451782f702dd05b6054802105f5055e212813c824330f40d240a1951e29ec0058ccd014204dc5f68a78814329ec66681211506031463180a1033e055c54a8a9306ca2282050ca7b151a02840b68a8a82af04845418bfd1512055c0d18321073a39341628a9118ca0c2c3c38b7f14fd068e1a9812115062ff454481571a162a2c17f82b30b860bba0cfc367040e316a0b6c121150603145be4121801633340908a8b150a0c8408a8cf301fe01ac04e83a504aa006c607412182422a240218327150a0454035415794f60fbc1f88c37152504861a88a7b1a160bfc159815707322a4c1f7812082af0acc17f8a7b06a2342c54883f102432a1453d800b022a31ac54382ef053a17242b68156801b2a2c53f812114fa067c54a8bdd145e32d4006412183de0154685834d086a2a541b3836d151a2a4c03a82b7024205b20cfc1ef06ce2a341b68a93024201d4685834d182628bc0188c91118505ae54a8367151a0db45498121056e01d402a8d0b069a05ac54081ed02db3244292413f82da2fca09ec2cb1c8104a6018854f14f500160d781ef19ba002c66685390af20184667800481e333741bd40d384b638f2064c405084502de08c80ff072a0e7c50d4067842210e400f4023857a2dd200ec13b17c100461298a84800b06bc05b80050335002e11980c9004a034c06a80d714f201c40058011003a2a541038211150629fc66e805300462a2c1d48a93075a2a346e183590ac1008e005801d152a084453f820d1502058411980170136081c541806700a6034c53c8213150e337406a801100e2035c064802319b203c4094856718ea162c04a81b906ba0734549818b075633aa078c00b003a2a541088a7f040e2a0c119805319ba00440698a7900e203c4201854c81e3002c00e8a95040e084c1068a871502005c04d8a83042229fc0338cd9150a05841198c73145e029c012802318f616f40dc81bd039a11540c5833b082210845468a89056e0cbc181803305b9019e0d78b79145d0076033800b003a2a0c1018a7f00a6034c53c82011502004403882331a3a15345bd8ba1145d019e005801d15060804540820314fe05840538233004a31ec0de845508ae0cec546401d803a29fc54280d501ae008c12d8263034d0076005809b002e00740d78bf1145e33a4545401d99ba004400580a701a629e40388233004a0074549836100ce28bc0788a8b027a109419082fa827b29ec0298cdd0aa616545fa8a810416086c54340f199ba109c6ea865880cf004402980d314f201c41198c89190a154c62c80671516) (q (ReplayFast.packedGroup 6 0x516019814485e302f459542cb867a0cc2162c35119fd0aee05689ae8573088c0f0414389ce27c2095c14302550aa617f8e1e852f11bc307429588e63572140c2871dd5099e0258c32803f007c5368309060a0c04535401f803e099c187830b14dd099e5eb831114d1007e00f8bd884cb37ac5d64263841e06a2130c2d9076a27d20adc4c9076a056a129c4c90c6a3b2430a84a71b59056e1bf86551d6617ec0ad83d2848b39a427b42438b4e092211ec4931c8908de13d88de84673b2427884ad1b7d08a67218eb7194d08862648e5a843f0fec2fc421b89960fec23a8c0b1b5908661fd8dac803f007c5f1416982d2107c69740b1835602c2109c4cb099a2682108c44f00b5083652982c6841309ac1cc8db6840f0fec05042018b6609220fec4d7193506ce2bf81b2837b05ec0de41f98bd6133c11b863683eb133c27f860d0c763a8c2da83ed0541079e1a8837683af00e416d85c1010506f626786390a0e185c2d081bc83a311dc0be86130b3206f651284148373133c2f641b784da362a0d1cc21055506861df837107ba3afa0cfc49513d2125a0c9c43912c505be0b781930f21066e0268e8105c901fe03f81d109a10656437886905b221aa0c9c78502de0b4c3c4416f8f061e120b6c269055105ae2468e4482c7320428e41619222053c47c415b867a0d0c32f4145861e225c647854e828318d42568412827f11d42388a22827b1234692412987b61812093c46b06ce3722078c17b012208fa06dc04100d5034e0eb841481a305342d540b9911e1d243e78e43112102de2488cfa81430b6470b4093895a2fba048cdb1082d019e38e871280c31c1438483b50e1d013e53a8a770a16299a00fca6d061a29c2008c0bb0b21003626184bb04cd002e0a28132800f02f468b4005800a02ac0508a2f00a2002c6668a8f14f6001c6368c99001a335408482cb150a2a4453f8257073a2a1c545813903f60c1c71d400d80c229fc00f8c99000e001453d80ab014228bc0288a8504ae2a1c09c81fb0ba601cc540806114fe02845178067035a29f4002800d14f62a3c055804f1512196c250853f152a179c68e80111c6e2a42033c0670536018453f800718e2007c1208c1f150217f4002800d14f62a3c05580a1145e35f453e8c5d1c6a326404881fd150e2a545c385170a122a4c03cc3ef07c1019e0308a7f000e31c400f8241183e2a0407b84ed000a003453d8a8f0136028451786bd0442049c4eb815b072a066c54880910ac90186165801f801a018453f813d09d6007a030c00514f6018454583a9152604ec5478353073a2a441f880a1145e0c4400380ab00a2019c04982f90f0e2314353807881271ebc474869900f3064c2e94067800a29ec547806115160e7454883f107522a4c00380ab014228bc028842505e62a3400e819503321d6a030c00718da003454780a1145e0c1c5f28c38803f001c6368005001a2a3c04d80a1145e04f42128dc5074a2a2c64c8cc6800f00340038a7f027a13ac00f8a91072a30f464e80071845007e00280a1145e00340038a7f027a13ac29a8a7b151e02ac04b800b06220424094865b14fa2a2464b816304c2270a003c5dd0a6a00140068a7b151e02ac0508a2f000e06b453e801115220c44084854f0cb600ac544804f08422a0463c81f515160d443218cde802329ec54780a1145e0e741cc8a8b15260c1c3264007800a29ec54780ab014228bc0088a91073a0e645458a93060e0d4409d8061000e04040fd8a8516122a1a008c31102120182006c0a1018e0012003c005015602845178051151e0c1c65b800302ad0016547801f001a2a2c0038a7f00220284517839d07522a44549831107d600142f080f080bf00cc18680b8803f003454583a903422a4a006ca8f05d600440038a7f014228bc0d78ccd17ba003454a801f150201ec723401f800e29fc0398351014228bc183801103de06bc66e80510c8632da003c01119ba02845178051003e07ac1088209041e2a545408a8700e62a3c1aa800715160c1c02f8a7d02c611040338425090e120c285845715262a346b38b9d190e2a22033c0a1145e004466e801f04122a04547800715160c1c02f807914f9001e0038a8f003e08245408211152a029c0088cdd014228bc453843f1512189c0cf8a8c800f007c1088a9500222a3c1048a8100e607ac66e80a1145e0bf402f8a7d00ce001c05b8a8a800f001c2128079859638f2003c079000d019e008801f03d608245408a8f00e602dc5458067012502de0b78bb6812702845178011150a337400f820915020bf402f8a7d05d60cac069800b199a10cc05b405f806206c402f853d0b2a0862033c0a1145e06c453e81631acd007e5478011014228bc0338a8b003e109421c8a9503e601e400381b114fa313c542400799ba028451781570056001c01980310c622a2453e85cb0842058c2ca8cb9031501e60508a2f0a6a31b414a401f80ce2a2c0088215014228bc6668c4b14fa00c40d881570a7a165460481a502d6007a033c43f027e10fc666836b003d0046541801100ce29fc21f813c80cf2a3c5418ccd01a2019c1aa834f152a2a34103807d0151019e5418c39150605040338a8103ea2a3c68580a1145e01440498073191215e42c682410aaa180c0688a850022002c6668079151a01f40548205150e03fc08c83a91522) (ReplayFast.packedGroup 6 0x9842898e8d10a90b061da82c088033104522434385aa117213bc27706860bda13bc27717d218f428084d71d9211c442484430a022474492891f08020dfc2e1427784ee14040fe43438a020d0a1c2c67d199109de23784711245072623887e280c301840e482770e2a0ed438f40618392161c0e482770a0213bc030834388e207f213bc1c907860ef449741c9839222d40e482770de10b061bf85f5068623da13bc1c910aa09dc26b84f10c8e182c31f8599039239fc1c2844f13e6269416089c8870b135c278863f0b3239fc0e489fb041e1e7213bc1c909ae13c431f859910aa39fc4be420f82f63a5a0e4c1c90db607243048471107a382c46441c98c1e13bc13b8625039205d439588990da235c422783cd01b6152a0e4c6290c4a183c27782770886113c02d83cd1666072430a8b611c8206a41078aba839313bc13b83cd0c1e110c26b84f10c9216e431e85a30c7e166428087710e8210042e1822d1b5e07242a8824c83930df42118ba509760e1424881c915d21cd22a8c2cf068a296c5d78427178212842a88ae90d8a2ee2248c2150942124414f462989ae13c431f85990c5205d474b88448c53135c278863f0b32183c27782770886113c02d83cd166618a430a8b610352258c1078d248c531dec35e8e7f0e85189630784ef04ee18a40ba88990e82113c1e680db0c4918a6221844f079a2ccc436881d034e324c0988b6114b6152c0d686ba8c4b110c71e842116c2065c6bf88708c2b06b40d58a5b15722e12307c60f10a2183c3768e0b1261183e23786098a023b3a18ac059062918163988ad502f21f1a301c4710fe117fe0a389a88bf3176c3f543d7876a0f5a1f1c0bf07c5024e252809280f30d4c03c45c1817a17022dec0bd0b7917b6273824e8baf051c4dd40b183de02c2093c12708cd050626581408b970d3c585457b80a615ea049c505012501fe10a807e8b8f02ec62940078276001a03cc13b00f1170e2678ea88b830d444b545bd82761f7a1e7c3cf13b50a3e277828e879f1fec1e783bf102916d656f8ece8b670b0c02682e68b5f0b5c16a87048b5b0b5c16a891c8b0f161c1da83c30db9147625d814b029214721f3c3e718fd16560a1819f01323bd22c6c9e9092e34922c5c4d71d4d161e37083bd11ad160650083b5142d15f644d8888870323a41da88da804b00941c08efa8aeb05241554567876a3ba22b2c5650ff211c4400456588e611e44cd445988b212bc1c4401197d219242dc862f06c23284752813b0021158616989e28aa714043f5454d90fa33d424d833483c3361c0f0428b851612646e3420381c60ef474241e1834a080c0f0454b94b62b4c0818b048a7f13bc02d453d88ea18320c5c0270036062a297c017011905ce0b984688a533aac3a44047808e04ca236c52908da26e21f0c1e107c20792294c46d08e2265a293c4d307b61822292cdb706da3912290ca2d1d19147e27f85011445144e280895089cb11bc314428f89ca244c14788471d4613ae23a890a89cb051c48d41c99b02072224ac4cb1b31084e24682131a71102e2508ea08417082c20542138426102a22dc6110c4a116a04fc285013e125225ec73313d22fb224fc227033f050c0cf449184f63492245c2d90df5121623b8ac688db11d4237899a88b3354c2548ec887af0b6413084a7095219fc70b428f87ae24620e5c1cb1082082c28d414792162434201814708b20a3c489445989be123469c8ea1081639741094147828e242a109c20b02e60fb44df4147921a100c1098913028e116424289aa88b30b6423a83fd08da111c4de428f921e0ff448b414785b211d426f848d028e34e4750814d0816082c147890f122a0dfc6fb86190be238441c683b1180209b442380e30dc5102e683845910e5100e201890a828f36f42d5814d09261394205848b0b9e279c5fc8d6d028e0894251448998de0792201c9131232243c48682d908ea0f5c75943fd85b20cbc1fe8eed0805121e1da8ece890b0b6450343ed897a21d41f68d0c88db115c507445f89aa326a22ec2d912c10c7618e829e88b3103441244578a06243a220ca49084e29a216dc2b305b510fe1598836886711d4219443d95de2cd41f78b30887328c452e83ef14b110de1a882ee886b11c464d44338a0618d2130c47504c110c623a83fb13bd10be0d88a4a882b2c8c27d8b28881f0a344f4419f833e125469244038e2e0ba6174845887f300fc03443f58e72209a0e7c1cf152d0a6628c829887db0d9443a401d87de00721f1c35506f50f86023818c87bb13fc4ae41c1881e0704233407b80f6392200ec34f017a007462243d39332271c16b89dc87a30fec0bd8416879f0ee41da87fc875b1f743ba439f9ce61d4c1bbc17902f61f5a1b8c12b026501ce03981ed19110dae11f85810369034e23b821702f2034a050c2d91d2602821b3c36713c211e4418436788ee11d4407436389b20f6c615420184020a821afc36306be3bbc44243638da61b5c1d986d486bf0f041db886a86b70cb4245434589ce0af412782fa84a711d4129434387f239c2198c6070b6a053c1988c2e866714bc75c433190c60fd218ec27b02790c6623a81bc82bf057c0ae8b5085f309f441c429782f60a5a17bc91d076a24820fdc1fb132a0edc37d41fb87660eec38441f783f607dc5a742f391622552127c3e5049d))))) (q (q (q (ReplayFast.packedGroup 6 0xce46cb822305560a24291808b0a2a3972045c22314e61b240b281ca809711e4111804b016e0aac0ba827b011610442698c3b0c7e18f430985a31bf22154125863a8097104423c8223016e0aac13d804b08f60a4c045c45f06ed012e693822303820634045804b0c110cbe19789e488f3104419cc189016d0cce23b8642865f285c1eb8a0085df0b5c2ed425389fe255210dc503043508ce1df847504a60b54119429585aa268a141c70b0e220b4c37f42618b5e122a11ec41105dd07f62658a18837f02f4694416d856a172a0adc3b5066502de05b815b050a237c00680b702b61494722816b08f608f4142816d037e07f420781a283fb202c0fe89eb0cd507f633c88550cd209820dfcadf001a202c4a28ecf19360f0c31c415b816e056c1118cad06720aac1448a7282b7003405b815b03fa123456f8493101606fc2c58c9a82b7003405b832f03fa139c28c83d902b606fe0df813f0e5e0a5414141bf901627aa0adcadf101621540df864b0e921d2c3a2815b0e8d07f6006832f15be202c0fe8ece865f02dc6ca82e9893e148a130c2e910920cbc42641bf8fa21f2c1eb87cc827f08b43aa40b784c206fc22f8261016e00344f1851f142627f409f848688bf24ac22f87a107ae1ed222fc47513d50986130822311be09ec74e8292879b11d476041bf837e003445183779102227c1eb888c85071ec43c983d70f3906fe1308377016e0f3442a41359d3a04d205bc261057206fc1118339195a117c25180b705060aaa22fc2ab0a4234521e6cc3b0c8a088c74e84e4862b0b4c18a4377801a2142130c00d079a09841bb861513f227ac39e4377801a0f3413086150ea60ddc04984a7193509861e6800d04c23b2c11084750fc5098613083ed987618fc27f854684c330ec31f861309a61f2c3e6847504c10f360068955001a13fc26984791935098613082d907ea106a177c2d905aa17fa0e4c2d90835057e55082ee824f07cc70241259dba1932077c063018d0036221844f08be049c29f81c909de003443681e1024a108c20380ef079a09e440e8dcd02621b2c6bf83d50a961afa077c67d103a022c0778028824b03dc365886d039a13a4120841103c203dc1e682cf04f2296c1ea8b3316c200c40e5815f16e606042b88c1e801b117c0e4853f024e0a2c277886d0a561b2c1e681250846069413c84c10986101c0068143181e36ac28b83ec824b13bc36582d102490fb627b85b50c920fb42dc8491094514ae07b8126824b13dc09285b488bf049c29f80c9080a13a42468465139a14621f6c52b0c061fda19ac4c707da1192134c269055d072622781270a7e07242508e448593282c2fa41c9824e13bc02d82850555049e0938061039221b43ec412789de072420280c9024e06fc0648335059208420e4c44308be2b7c0e4838088bf196c32c845f0191196e27782108cb313bc19ac211089e123472e83348caf0ee41c445f9818a07a22e1c48d10f90b2624682c9057e351a164c48d0592351a24ec1771131117e24685f8866b03242028a0b1836117c24e83350386170a2fccd47094604bc6e445db8772384223cc92308f21fa20e4c5f90bb6072222fc87d1a8e070c0538dc880cf3b3c22f80668cab1c6c197870e8a471234251445b88b637e2091c3c30245037e06f852284171234273820b0279126e3c087790efe0f5c3bd438187023b3a105c49b04161462325c1791d110e061c08c9a877b0ef4375464382f218a231dc8f111ba23ac1eb88d088630b642184281850235ea20cc4cb0831126e246863b1a7111ae1cc8162866b006c00c849d0936070c19a846a8c77340c28c41578062055a31cc4d50e45185640886148593209419a8d33014a0b22253c4a70c510e0626a84d70701084e24684e70426146231ac4750a0d18964a68ae1120118564f18479106515862b085d6894b132c507440d8c4e1894013840c89171bf424586fe8467129411942c19d160b045e2830517850b06180830b179107f60fe82c0881b103430a424389b6143c1218662890b12144cb84790ffd18c649c88fd04fa22aa314c4cb1d0d189617d8dcb0c4e029c0b9461595521192307c503128115762ae87be8c13202415545f58812108a2e7c977032621f2217c42f14890a9e6268d85054d170e064848f19e9114e2e7887d08a510be5ad830716bd06be2178a51148606bc594442f96aa10bc58e458794862d241838b44849f093c290430d9bea06b41868b408aff2cbc1838b308aa302bc63342e985d237e2132c2650aa237c452c455d8f2a0cbc3d44551973e0bfc52a4521814e322a266cb3114b206b45af445d8afe06d222cc55d02190e3626686390c2e0b5c20984b31aa509de4b682d912f1018603088b504ee14040308459071a11c40308c9b09aa110c1c0445980c21404767847111510e3646483b511950b0675788d884ef018413b850109de132431a864109e63b3c26a80f508920e0213bc46f08e223320a0c4b30719018613b892704ee25240308505028209dc42a889902ea24d4160893e80c309dc22c89f30282018422783c488b309dc49a83b500c3135c279863f0bd609dc03084ef10aa3b7c22c82d308ae0f241398520828309dc493827709ae13cc31f86130c82117450889f308ea0b640a0445d84ee117423a895088bb09dc22e83b51269117613b84d7126a) (ReplayFast.packedGroup 6 0x17842ef801d036216fc2ea81ed05ba116c165405f96ba0adc57c813b01862d4c02a8b5f06a60a64055805f169e3874039405f80922d7406180c116be017c0ab81dd1c61055e52287ab02ae2c6a02fc2b716be0d4c14c8de8800f2d7c1a9829901560dec57c805516be0d4c14c85e10bba321402f8ce7000d017e0618b53013a07cc0f68b65169e118473b402396c60c8420f8b5f06a60a6427285e10bbe14e42df85d50a86008c5a980c3018a2a6c57c8a45005a153c296402396be07cc0f68b6500462a6c166838a804703045228b6505322d7c0118b5900660cf402f82b505960b740d8845a89cb0a645af80ab06ea0d0454d80c30c562d4a190cb5f16c60d4c1908a9b01820e945228af916be0a6405584e5021214b61ce8b6089cb01442f085dd0a72001c001805c874b0a645af80ab06f50c861908af88717008c5ac432196c604ec0378b5f06a60a6405583210ba617741ba8341083d0c8614c8051148a0c84352429996be027417e838b16c20c2c1828b5916b60af42728299074a303a272cb5f071611565b0830508770ea45ad429996be0e2c5b0830b16b20c445228043060a2d6c15e809704622be41f8809d1a3210ec01180c505320ab45ab8d330c49107e5fc8b5c87170e741c542998132026c04b823105310e2e17e8b5f085e2d6c06280c100aa0bfc5a98a9b15f22d64037838b0a82107c5b281f3000e0cc220fc0c516a601545af835115f2030454d806f071615042e38b57083e38e45b1441f818a2d4c0608a9b00862d7c57c838b0a82161420f85490bce0d4405583ef06f1107e5af809d06822d7415f8e2d06760b8c5a784550842358c58d438b80860e2c1a08d5716b90e2e01b8e0716362b0c08e8c1686ef008c5ad434b873a1a1a198c39916c50c1e57c8a450206318456142db8bba38da161c9eb0ed9099e14580a8828317c40a0425d89fe3b1212ac42105bd08ee226814683cf113416f419d805e2bfa0c7c18f033a28d41828a36833b0c1c1848b18831f2c4451983111625062e5de8a5f060e2eca0c2c73b030a1f7476887d4830b1ee43ee88308307136c1248f110c59058607183b70662035e2cc85eb047612dc1c540af8b0e01964f78311060a28fa01fcb2506122ca2015c44d042100a60c28183005100160808c93015e00fc120802b01760584161806501ae0ca40028a9915662abc12d8399073a2a7455b8ab100a607bc0d580df02760d7417f866d031d00160028101192602bc01f802b0586019406b8161017609041ce825b03162cec59b82671671062e0ea80810a8a15e406f8b6b16d20aa45b340df83de06ac70140058202324c057803f00560b0c03280d702c202ec0028abd15ae2b6c0ea83471a42079c1ce8ad881af09042a5825b033a07bc0d58e030aee150c64f8ab5020a0012032c2c30202324c02080650132037c06b8f0c81bf0404649804100ca00fc05782c3182e097412a809701be05841a580db064203ec263855f083e062c0e684e5020a15c455a42c3820203b606680ec84cf0d1c16681e79946079a0b0c10105b502c606682c304cd00ae08082db016202bc080816118be031460c806d00ca00ac06fcbcf020a2b6a015c34b015e00fc12d819d0a960574029802b0202324c19080df000a2b647108adc81bf041455a806f068e037c2a28e0686972f1c0828ad682c302c40808c93154a2e245c78105159236ec5c68e2106422e2a058c32902020c940578c93158236ec5c68aa517122b241a38e070a8a0e7464282c5171500fe057803f100502be0808c93154e02bc0588325172e2e4c1a38c8d1596381c2a485e702c201b406d80c5069614b20b0c31f03ce2e52058c1011926058201fc101192602c401f81619732041456583771b7500fe0588101064a2e4c01f8b9719260584062834b154e14b61ce82a9172900fe058810100ca00fc56581051bb22e620b0c10101b602c4649816106ef0c8416d8b99154e2e5c5c98e21172905860808c168163058405881010896036a058c161084a0404649844b09f614fc6dd806d018a096c0ce8377020a14b455a80b116790dde0028ac901622af20cecb6d020a2b12058c15d016206ac0ce416189f604040b0845100d90586080858b013a16bc135845102c10b061bb8ad510ca05dc3fa416182020b6c16081608b5f0c84676806a8b170404649858b18be0aac138458b8202201c099457185522f2a2a5cb3d020a2af216dc327059d037e2df8bc705822f2c16d82b301bd14f61e3853c8a7f040429ec06d00d6026400b80fe8a5b13ec5c7810515f911ae26f839908d6395a295c8170f32221a13fc04b00c105960c4844f02ca2ffc13f8cc1031204f402d446b829211aa294c34f067a19420f3c2ff03cd14962968776847b051c2eb823d133d148664985f900d9147e1318963184914565ad835d16c513d644e84f51849139656d8ad7000a0aa456c44098812060c21144af87b630b46d144a7899614f224ac4ff0fdd122e0bd8a1c890f05ec74444799aa612cc24a445f8a523aac0bc87ce877b0ef435b817b0d8d10c61dd8de68827132c21843d388ee0f4a19cc33908250f4e0be8628867312bc19c8618852b10441e982d905290ef60be86b886ef104430243398be23ae2149c2d705aa25a2125c04305c9072e0bd88548247048c1de892e80971044025808b816e)) (q (ReplayFast.packedGroup 6 0xaf418d8cf8806b00c40018085029a35b4342403398822a6a018c03307322be45af80bd000e2d8c09d83ef02aa15a40188b59006631b41628038806700c45ac8af9008a2b0c5b0812b15c6032c0038cab0ab201ba018c00f00922a6a011c5bf0bc21702007cb5f016601145618035000e00cc5b0803116b20c2c1c382cd004615140078d68806300cc5b08b5f0166011456180350006013415e807316ba0d041a780830062152417e83110bce29141bc804318ee0fac3de8b6280e72fe4026c03316c22d7c0228ac3006a2d6c182835100620d045ae82bf15f20d440228ac3006a0c14018834116ba02cc00383f105e2178c2b68155027620945b1403396be0114561803500660e745ad804d00e62d62026c351068e0bfc018403396be01145618035000e29146898b5900f201341a0803316b901e61ce842e8093356402482bf089e0b9a019c323073a2d7c0198087148900ce03c839916c62be41f78032810f0afc02182e080f32d6c182842f16c201ce08b832480df011456185630b11018e1a082e100922a6a02fca0d197e14a2019c0ad000e0aec019853b15f62d8a02ecbf9075d013615d80ad195101160018ca5148a2d7c57c805f16c601745ac804505fa00cc0268a9a806702f400382bb0a6e150c6b98032809b291402f8b63009a2d845af8007025a2b8c09b89890ada0ea43c58b5a80bf01345b08b5f008a000c6528a4515f20bf4092889680bb01345b0800300ba2d8c57c8ca5028a291202ec2d1009a01140018ca5143d013602283c916be000c02e8007006e2d64506853b0ada2be405e8d13153604b4571813702aa0fbc19840458006013402f8a45008a2d640038b5f0262344c54d405f823a12e2026c04516b22d8402f8a45061e01346c78402809b363c5b08bd501ba01146c7805f16b22d84522830f1456013403183cf08e6016c03780c9091a0594229406f878a2702031c04516b22d8402f8a45061e363c36581cd148a001c319899d153501363658eb101ee03d2022c045019a330c1e58f18808b2d840268a4500c62d6c184800709560afc5ae8045038e2a6c2e4812d0ada2be4571813700d326245af404d809a000c0344063809a0af4170405f80060fe202ecc7d1489011618482b706ae37a415d4039873a2d6a003c00715f100de0668f18806302cc5768082805b156c0864023868e075a003c007148a04040018b5f0046000c70d8b59073a0ca460b8e1916b6373458d8b5315360754154402396c204146528ac2800f04245b0839d02122d841cc8103158603340808007008a2a6a003c51516b6033478c800716b233f403985c4800f033478c80570695000e02e8a9b01862d4c0018b6315f22d7c1f783530532001c1c9856e800f017454d80c316a603040018b6315f204ec5af83ef000e02ac04c85bd02aa0a740808b5704be0c1a001cb5f00462d64001802d148a283429a8c6d058a10ea016c43b00462d640608a9b00722d7c1a382c50b8a150c02f40038202008c5ac800716be0ea45ad835101aa0e646878b6104be38845ab80031535008e5af802306aa0d441bb8b64804700c40118037148a00b40848af8806f0ec45af8af907e2030454d80c516a6010c00384bf098a0a645af809704be03541d48efb16b6018c0878ac3006a28545ae82bf091e157c0b8807f03c61ff2016c00716be02645228af907522d6c3c5856d131204dc06c8ae280472be45ab8023148a031402182ad005a00c61cc8b60805b008c52280c516a60a740f8813900062a6c037800705322d7c04c809707e200b4080810515860ea46308b5b04620154158815e805b01bc2a886a301de199a011c13900062a6c14c8b5f005a0e645b083f1003b153c29d856d19c9000e14c8b5f015603040618a4516a62be414e813907322d8400e800300f100761f8810902b2153a003cb5f000e00741aa8351069e2d945ad8b5d07420e9c6e0401d80462d8401b8a4515f204245af83f115fe00745ac8037148a001c04b802f00622b0c58d83ab074602c203cc0510b8e0b6a00ec02316c200dc522805d15362be408480070752007202ecaf9006e2914016802316c2001c14c8b5f0a9e14dc2a1808716b201e402e4087806e29140118b61005a0a642a7853700e7150c1668b5e806f00dc5ad83a9000d00de0608a9b00462d840038b5f006e2d640398079868200ca039cb5f06a22be40118b61053217042f085df190a150c657805f81822a6c02ec0ab010500de57c80c115362d7c1a38cb30b8100ce4e68b5c80470e64003401d818229145ad8299015600cc02e853516be31b41624007800e2d7c5b183ef15f1001e5b1802316b6001c54d8af900de01545af8299037e00745af83530532017c52280c516a607b45a783a50bc2177c6428543006e071c5ae403796be02ac04d846100e600dc58d81c5039a021a039c3471c5a0afc5ac405f96be0d4c14c80ab013a017c2f0837506820d1c5ae8dc916b1017e14c8b5f190a14e415d810102062b0c06682c51e322d6200ecb6515f2015414c8b5f003a19342f085dd00be17f4240807880bf0a6464281ba803b2be40378b5f053206fa003c02316b601545b1829916be030c5a98af9000e2d7403a801d16ca07cc0df401d96ba0adc57c80c316a60304522805516be2d8c14c847b003a017c5ac401d86a600cc294833d1b9e) (q (ReplayFast.packedGroup 6 0x95c0d182788093099448c40458516029c22180f3019a103c0a1844f01920034211844d0982101c19d80ff134e145c2518c5b01ee03ec63583990d960114001826500922e941ea843f166503fe27481430846130c226828b088603cc20781a304a103ce0d28c4b0be903360538443089e050c17d802700360d142038423030e103c67080ef0946148c420808903c9029e3498a4f089a110c34d86a10d3a1a3426a843480630fec1994025892e3092005c0251b1e09bc00586bb04d600c449780e3089a114409f876502de02c41c7403188a2002c018844d1b1e09bc35d876507820b7c0b7878d010b0dcc4fb4031801600940188d8f04de1aec0718765078209ac3ab822d089a05bc1c7403183ce3bfc3b2402580161d1402f844d08a21d943a382df1dfd002e223800b1b1e09bc226845105be03340428025003e21c43718913134603fc0bd82950be50096066845104d6363c1378085089a111c012803105f638bc3de8189014e06a407981af01aa03fe05889b1076e268a079cd8f04de0214223821510a6062406a80f302f60492066c44708a20094270826b019a093c17d40cd9b1e0a9406640f381e602c407f810502120daa07fc2df15e22bdc5798af50a1608f2079c2df148603cc5a080590479029611684dd002f168c126400b88a2005c22682df1b1e09ac005867b014a03341528223044e163400f8701122612140de40cd84d6363c270826f0aea03fc1c183af055638e425140a5884a00946c7826f04d60bec018809d014a201c63080ff0a5e04ca018ce2f1cb900962708d8f04de09ac1068024802f363c137805f08a21134212814109c209ac16f835f0016053400b8e81055612840668c611a1e029401882fb025a007c58a8b0f067a21a200bcd8f04de10940a0844d08a20d7c005814d00be0b7c6c7826f084a09ac15588df044e12844038133011a005c00d80ff1a1e029417d812d003e0654587414d9b1e09bc15281af1a4e31aa005c4511b1e09bc64980851b7601ac00580171e1905160f480410b99050613582631c820aaa096cbe317ce109c5b7412582ee20b2054c4970152146c10284a2824732f452c411d8bda32c208bc22d1b6609f46f281ab0305044e27d87aa821f0b5c2f9410d8a0e106407ac5a1144903661fd83d281ab02f422686ed0da21aec06a86f509fe0c6437240d580be02f406a86f1091a3a841ec84510dc61b943748da50dcd035637480bd089a02f437686e507fa1b9a05ec6f30da2035437680bd01b103be0a1840f04cd036648386e481ab1ba437984430dde1354279863f0bd61b943738123089e384416986e2818705ec11f80f10282167a060c6d1017b05ec35d40b38c2605ec52040b187820eec49740ad8272054a055c1170a7902660c8830c810f0f0418a408595720aaa041cf0511d901ee202848d066901e61468ce080ef34e461a852280d315fc51d405f80c6017c228894a80bf017c224806280bf251c26a884f00c601a4227805f128901a6279863f0b32213c0318239096a01a4227894480d3384c49040638eda01e403d894700c601e44a5807b128e1354034892f109e080c03b406982ea01a4006844d129501ee221806880c7018c4274079889a01a203bc0f70dd501ce0bd821703a21172034c069129624444a2892105aa11d442780730eda05ec20d861b0b4208fc03b81b70dd501de071892e80e724444a28921109e22bc3b6806f85aa11d40bd8dff041d01a6490884f128a11d4161406380c6252c457819704e6018444c800302f6173c4a24063929622bc031849d0fcd018e4a588af032e135c6c982371c19017e0bd876c80bb1664107404d9cf20862024cbaf1602295c5d581090caa1ca2022cab903162462021c7c30e7e1cb40be875c80770e7c3dd883302ee228a01bc113006d003e1de800e8073054415183f68067065c001403190ea0172011c0db0a4100761888b26801f1b3c36c81770d85001e258880c80072be4003800302762d7c05e83ef02aa15ac0078b5f00662d64011801d00622d7415e80628047000c5af83ef017a00c45ae83590276001c1bc8edd02a9003e00e800f15362d7c5ad8039085e0c140118dcc807300c45ae82b7190a10dc5af403582ce08d2019c01d001e2a6c0018b5f07de00c45ae800700be100200ec00316be0fbc05e803116ba0d640228ac3000e0bf40198b5b003a2d6401d82b5067a017c1ba8a450bc20c7c2df887f16c100760198b5b05fa000c5af83ef02760114561831706362d8400e8a4480670bf40018b5f027600c45ae8007056e00cc5ac832316c210dc2e4856d131100ce0188b5d056e000c5af83ef017a0d6419e83750bc2321421b4023822e2d8200ec02f0039000e5b1803116ba000c1ab843a80072d8c01a8b650006008c5ab8033008600e40fb814b00f5010e5b18055087500e60118b5706622d8409c803116ba01d42e98569000e01a201ac02316ae07fc1988b6116c60ea45ad805516be04e40188b5d00ea001c6344033817a2d7a011c33116c20114561800716be0fc4011819d1489008e0078a9b06622d845af83f1017a2d8c0188b5d008a2b0c22a803516b600cc5ac833d004600e2019c327006500e619e88948067003c0194035800601dc6808b65029a00c45ae8369006a02a46b681eb040a2d3c5a983e30bca05b43008b590906) (ReplayFast.packedGroup 6 0x5d403d805f077e01d203dc565070101e62778275011600346cd85948093379441f4029805601e40388049084201ec014806080f701e4226844f12b6017c4e98929123224dc4a0847106fe0ecc7734079809200ac2e181d90a45019e6e3807909450126033844d00e209cc221844f010601ec0248c49188207a2041c1931c82128a024c00d089e113422180a30006020c054867700b607a425083e7009102a60018957032e231c46983730245028e03d800d089e113422180030106016c60d8d590262206c691843d087206b43d9855d176901ee22788290886113400689570812069c038842304e601ec25d805b0112147424b851907ca02a2038c02b195a088c051819f089e0aac36480710e0631bc1644033827207c4056856d006502e605c848d0b8604f402283e71abd02e652782e881470a1c24c8d248133025431f84c90c1a088432e4095812a13dc27984d5187613bc4db84490b01025602f840f0286011427b84f309aa30ec27783b5077e17fc22489730afa1ac404a8ce10a461e6c24389fe812b13bc4b980a7103101ce1d980ff071901c6113852280cb01c4093405d80e215ea01fc0710aa900ce0388094804b01c4644401380e2004a00ec0710b21001e20880c70312111c22f876b000e142401280c70626028c09780fb09be007401980a9018a01a2019c4df09f602a406280ae803b001c0638025025e142407d801d05fa0d1417d8027003613d401984fb1c9a2c7404c8a42806730041cb840a803b001c01280c70a1203ec26f841109420624189812f01463a8405480c507520192003c025018e142407d8411088e001c43087cf0312117c05c87490c36085c2c1801d0369001e06883fb0a1203ec01280c708be00cc23b8d5b0c32186c2f885a1007e01740808007101a12dc116822f047e238445e87591d72034c18c80e90451017601f80c708be034401984771ab6186c2d08411031200941388e99164622f410b8758807f01741d88c0104da142407d82fd088e031c22f80d1006611dc6ad861b0b4208e4115811d0822062401288ff01ae085c01f807281af1b041e087a280bb031c22f803308220624012841511fe085c3b54033818e00cc02e814909f6035c6c586cc81af1424063845f01ae03ea0a4c509018e017422f80fb180209b436680d7821e204a02ec50901f60ec4600826d0d9a0f0440f40338a12031c39b845f0822062406883fb01f6111c28f87db00ba00cc26e80d7032e187427d842d06122c7208ec4df023903462238891004a031c28480fb0822261c410817d03121e940398217003b007420a409f81a236f2012c0250512309404bc4a1055500960638209012e050c0124097801613ec04e80971de9009604f86810049051e0ef84fb031d04fe09f8d8c828b31040a240c789be10440a18db5028202a46708089028a031a0a0c14913d104fe27d800a825b002c6ba412587763bca07fc2d7095a141419c40078a0a001a07dc94301f603fc0a38451128103fe227823b135903ee48780fb089e24ea07dc91f089224f474782d91259035e0cb805d02f606ca066c0e301ad01fe268807f03a62c8a03acda90fa63b3a038c07501fe0334038863f09e6135434c80fb0892051a07fc0cd00e218fc27984d50d3213dc61d86b30772112435440fb819a01c431f84f7077e0ee4497407580ea03342218e9f0d3101d631f80718bee01c403a868f1a6a1a42079c4cb0c69033634f80cd0d1e1a4403880750a0634d42fd84cb1dae1a2a066c44d0d29032672586d08097053c6a8401180be03cc1eb80cd08220a3c07982d702b612cc1da84f70c7e184c20b804b0c9216e4323860b007218f42d1837f096e029c454801101f6032449540fb83423b1c1ef8ea5183a1ab46ea401182b60ed427b863f0c7a168c25b84a912ce212402e868b049a03240cc892b00223b1a079c0cd01e6264c46483bf17d218fc464887700ba1e32079c233019a1044147404b819a09fc02584ef0e4203cc07d89691176258423a834309ae0dcc70a84f112f618fc2ec835b069103ee02583d711f503ce066804b09de1c844b68277125e11d412240cd8192033407d844901e503ee23a8e8f05b2088449c40f381e60334064832f00be03ec1eb88da81f711d413e81f507ae2222079c0cd0192012c079899107ae2602079c04b01e6134c0668475089225ec1fd804b0822217c678849a81e7033423a804b05b238542b384491319033602588fb00be03240538449019a23544f28e9f0c7e1664440820f0f2d033648e88a9076a18bc6a0863d17d6393c1ef86470c160fcc13e836f0c9216e42d180391d4a07cc4e886ad0d5616440cb82468193012c105827e814f029c4fc83ed10b1029e4fc80a7108a11dc06484f71d9e140442a86490b72148c10a831c8193017c1da884a814f012c02f89f902d6215428080a709ee151c31f40a7878603dc36840498286012203dc67700661a22033c0450055012667081e8808b00a4207828b028610841c28029084200340148045089a10744b288a5106a274c16880cd089e13a425e894b1232087468f84c5134e0f6449b83b31d66197c1b989d4808b050c6e4881a805313a42268029027a097c03d4029814e011407d80cd02860cdc22780f701b6103c06480a7089e0994221804915be03cc014856500cd03ce2038f0a8193)))) (q (q (ReplayFast.packedGroup 6 0x214426f8161036e035200fc011003e011400a80f501d2016c00684b1015a026407d8eac80b7004400f8045002a03d400683fb0225007e014800d01de016c054801f016d016e0778029001a005407a8413014d013602680c900220a1404b8e44809b01341048010809b1144018805b0526001c47e837f002a0044031886710ba0134038406380c63ae421881b70df1018e2f78617120a081c47d405b91fa114422682df0062262c02d83b305a6021202dc0b1089a25ba01cc05b089a1d32010c2d50061007e18c80388023008400884df003e11ac096401f80221144018802109be113400a83cb1b1605040b18063022a04ac00f898f043a0b92031c20d0f7900860108011001613ec15740218d02127a008c0a70042113c03180210172113c049803100221f040034021801a008403c809f82f602b2010c00d08ea005407a8ed5015a003403c820f0129005608e84490286005422184470d2e00342d580070a0600c410a827b013e338461080e901e6303416a810a802b00c400a802100fa365400384470886034c00880d7001a0b8c1b98bda823b124c251411381e618a2087c3730061042e5fb80b081ff00a423a800d801a254a07dc00d075903d6006895681e700340c240ef801a183a075c00d07b903a6006836681af003435740d3801a1ad2064c00d121102de00689ca816300344ba40ad801a215a054c00d1115029e0068928813300343f64095801a22da049c00d126d01e6006877480b700343a84039801a1e7a008c95b001b00e4003805b00be0034269801104a6326c4918931076a352419f852680b700440068954806702ec0194039801a196a008c011012a18fc2f580390062001c1778641099210cc48e4039801a0bf404a86410992001c04c843308de24ac26480950c8201e421986490b72191c305863f123a21243b3805f11f60bdc6a480b30072016a03cc0b7012a18fc0ba8079123a024c253407982ea01e404a863f014e00c405482d9044602b400688810446025431e8beb000e04d402f40ad9c1609a437240a98c26293420b841b07f611d477c40a7812a18fc2f58613016e05d42d68417014e12cc32b40a78c26293420d847510ed01e605380ad00f2003405388230152132430640ad81520744053861310aa28143a040a78426029c0548495094e1f8a054c63f012a004202dc05b0a4d028e23a81c88133003404c4089891624c2041c2d3006101fe00f832b006101ee2c7852a80df13b450d401384b2004a00ec0bb0039001e037800711fd01be03d80a90062028c037807f089a02244f68083111e0b4c1168124811302a4051800b00f6113416f803105aa02240c4845f09f62cb2044c13f014501be056806f01121aea056c0a300fe392c36f406f81461134044807b015200c4368806f0e31022672580a2810f0994018407b938a028c22689cf015221e400583b10062392c383807b0f1d01fe051844d0112028c054807f006202b444788790e92086430c85d111060324043805e815b24ec49680a300fe1dac00583b1015200c403d8e4b01a902260518447127901fe00380a910c200c4051877d00fe1bdc4c183c111fa01ec044407f836e028a038c05f07660e22003c84d00fe028c0038943015a01c423a80750f1d01c627f8070815b028c05681b7115902b606a80a300fe02b4497845100621e8c058807a815b028c05684ff01aa1144018876b078201ec18c89c481a308b413e859a818f0f0401840ad8146250c003807e81531144051407f80fe028e4a080a3001a250a051c0a31282004405487e51282028c765884c8147142405140a98052250404a863f09fe24ec42683cd123d028e108893a811b11d427f841901ea03ca045c2d700610226226898481071134471407f889a24ea03dc17b021d00fe2d8803f00a6091a03bc0bb0276007202dc34f067a0ad458f4047861600c602380311229011e2238046806300c402d891a806301ec3b2807700621094041807f10b5020e023844d122601dc018842508ae01fc18c895e80ff011c226800b04460ae40a28d87022501de3b2807f008e11344898457037a11d44ca807500ee06dc4c986e303f6053c06680e30ab6042a03fc047089a244c22b8869082621aa03dc047089a05d448983fb08ae13ac314407788ae20ec0de8475118101d60bd85ba80e3132c30685a501f100c63b28071122601d43e48457006101d6023844d08ae244c06c87e080e31134023405b8476011e03b891300e2246403a8913008e016a03bc91900ea09fc04a863f0822132422b846d0c1901d620180b900b501c6022805a801b01c4023800d041501c60388075091a36540a1806680eb003403884e7091a146414580950c9216e431f85f70c2601d403b88fc80eb12340b9832d01720f6468d800d0a1203ec29184910efa1fcc341898480e301140388db500c30a2c03040718992025431f804500e2183403a87e900f311bc3f54075814e11cc4a840718aa6029c289406181de050c2078225011212241c24047801a018201ec4d100fe073c551400d801a01c4045400d81160114045800d1b3601e42ca808b001a1cac25e803d01d6011a01ec08b001a1cac25e8075026600f4046809d089e022c221808b001a10841408c430a9a2b7c17d807b0232007a03ac08b001a0a04621854d15be0374221844f001a) (q (ReplayFast.packedGroup 6 0x4ec003804d06c600ac002400188fe120426c8001008a00dc13e801d00a6065c0374037816a000401b8427014a184403b820707a202b201bc3fb045a136401b842d0c4614c41264037832e00da03fc0911d2d01de049808b016901160008e9908ee05f476a40018a12000403b8015039a08b412080cf016e08e42cb85a301a6011203bc01504fa00041168b710edd0006116847b0002002413e8bb10b4e16dc14f82150945002600a802e8003000400a80b6800308b424084d904fa01dc0008009011e259c2dd85a7030216dc2b98593053d01de13e847f09021364037c0f90a62169c33285b718560a8403b829e803b0fec116827d09b202bc1248183027616942d485a70b3218842db820f085a0a7c02a801c800701bc00140799c66000a039c25b000501b608a800280d70444001400d801a000a02dc0950005014612b80028083027c001403d8006025403f401f81c6035200dc08b0ac1000e04c8079073a014403c801f0186000c06d80868007014400a8079003e030c00d803d001e2cbc5968085000500f603c801f0186008c043401b80a201e4061808700f2007c061802300f2007c00180c31b76006c02f810f00da026c03580191572373402081c30079014600a807901860b7a020c7cb01c62012013c5330082009c0c6403380762162013c0270032027407480c50022005404c82fb00d60144628824b0065014605e8051001a01aa019c101008e032c06e803300b6035a019cbdf17b22e44586805506a200ca023c04717962f3c0428bc6808f011c5e480631789011e0238073178503a6013809d01320bec00a8aad00fd039e5a480691685037e008877681bb032c04580d28017002c29240d780161892069c00b05e5033e00582c08197002c31840c9801604ba063c00b1a7d0036136800c81870f1c00640bd89c6003205cc4e1001902de0058780816b002c47e40ad80161de2055c00b12e102a60058290814f002c45f409f801609c204ac4fb0019014627e800c806f002c3b1403580162112017c00b120500960058904800b00dc01a805f000a00ec284800315b62c1c5e8814b07322f3c08286d1022a299402880b5005e025457581370196039c1f485570ab20d341b4836d06ca31b40128bc917a62f342408a9e812b0e645e783a91c522f246bb8bcc800b000c1ec803b12fe046400286d0806f002c001850904ae0a4201ac00d001614240018035006e325436840818126016a01bc00b00be012406e8093006e23f43a3814f00b2025201bc05f009203742578006806b017c01a80370093024c0634037806e0202002c00b001a2c1c002814f14ca01243a14081806a017c0058b19029e2112024c3c700b100d6368800d0006047c136805f00762f3c01a874708a2016a01ac00d0016000c02f811f04da00ec5e78a0907b2046c5328035167602040d8805b009223f201ac00d09f205a40678035098e02a421085b2812b11641fb408194ca003459d81b1035a2e345b5844b1c8100160028b068077002c17c8844806f003427d8003801a1144001401f87960032001c00d1b1600346c7801f064a007c006800304aa2cc401b82df1416111435d81e1099900de006844d0006003a00fcba3001a000c226801e80072c0c049800314b204240818bb915a200dc04a4003960604040018bb9020a03b45684003801a0f1c006810119262aac5818dbb059e036c0368ab915a22e8c598809b170604140408bb901560e741cc85450482138c5d68bbb072a32142bc82b306ba0bd406f84250242000a005c00d001613ec01d401b859e01b40358acd15a2027400d808505f62b3a04cc4470019025e04580c2812b0e74043403b8126025401d800d0202113416f8d8d055e062455c8b2d012e28ea01dc00d012a0404226809305be00440058d8d00760abc55c8007013e02641ed83f4813f0e5c043409985be2e9c52e809780b205ba04ac00d089a024c16f8095003e1aec04b8b2d1b1a003a04bc00d088e113406d8189054e29541118b80812b392c006409388a20032016c0e3019a00b2038c09300e2298c0338bca80e3018c0388a6681272f1c5308069178501e66c7800c80bb11d401084a4805308bc02e400d815a00a404a88a5002202e4075809300be026428385a1012e016c03c8177013e113c0064097802203ac6a984b71dc201e2014c0950172004407580790052003404b809e812b024c0568095014e0b6405b40958172017c00880eb037202f4064882f01ee0252064c01501e502fe0cb8242817302e400a80e8817303fc05340b780520032041c0830163016c70840af845a136c10040a987420e4403f401f803e0a0a04fc4cb0219025e04f800c80630bb4018408585fe00c2039c305006101c6181803080d30c240184067861e00c202cc059006101961dd803080c70c040184061862200c202dc3b3006100ae05f802a809b132c219404589ba309a015c35500c9007e2088260802b00ac008c04d0536007c03080110516005474d8045089a148c405401580c2004400f844d03121144018804d002a018c206806907ea051c0a7805a80c7018400f844d10160112030c01f089a050c6da801100c212340334045802201140314069815e13ec0344063803e1144018844d002a247449889330436001a02dc1b7001d011600f845100620134226805f00e6) (ReplayFast.packedGroup 5 0x1604c80050002253a002c0010ee20004002801908ea02ac0028001003211d4007887a8033132c26d800109fe006413e864f04ba144461885a303e602ec1b0813b007e120c74481ab048d00660008024801f09f4000822d041e05ec08b859701a2335c1b085a3027607cc05d803f052e120a005c09911dd001600080991165000604980150001000e209875680030014000805705be00f2000c425012611ec23e80010006002a002c09308f6109423e800100060014005c041116a189c23284690946130c017806b03b60dc2002c01508f6142423e80010006003c0498005003202a4212847b0ec2010c00581c114c6069c01b401980b6128c5fe80a90016011a002c093001e000c02d847b000a00542518bfd0a1202a402380d302f600ea002c015001e000c000847d000a003c0018001084a142423d8019014e010c0e081a701520e6c0224019801e000c000850902f6010c212847b0382069c05480330089003e0078093084a11f40008003003238f42848015003a23c412a84410116237200ec0150312109471e805b08f607046b380a900e20374220401980b60054013400f8006010404980b900b601b400a8425148600ac51f81a700f2018c00c8cf71479000e212847b001a00740018023012600540108189081a0134007804f0312016c03080e6809b109400e80030126008c206801503120034032804d00a2041c0338069157e066c59f4051800600740118093002a0194026847b084a10340c48021009f01cc015404d811201ec3a340238126000c00e800d00b610940118015001e0624026840d1689013602d842700e62c72011c00300b611ec00a80210312008c02c8a430f8a05dc0bc8850805f02e416384a301920bea011c003002a13fc397874101b21dba010c093001a2ae42514003809a024c00a80030ede214402c8021126201940164021805e053c02f400380a2024c00e847b08ce0134006805b0a1213fc00180fd0042008c06383a300aa1d04425805900ca013a028c47b003a0134049800d00b6109427f805308d2361c0118051004201543a0884b00b20194525804f084e0ea453840218042022c48e405587f6015407180651bce02842f7861707a21d9a02ac05d1239014e0e084630126130c260865300fa005405c805b075e0f8407e836519c1013600680d4808b298c01bc427148d007623e801d0ee500ae51c8427147d0076049800d01aa005442a8951126a0fec04580e301e100160e588f0800300140008034800b0004002801510a10016000874107f609f426c8197000a01543d64005832e09f4123827d0002090429885a70cca16dc727829f0542))) (q (ReplayFast.packedGroup 4 0x24c400f800d0032008c008800711e608b400d819709ba0dfc1c480170bd1006e049801a803f006401180030022005406a80211262284c0a783b7003e00b2010c4d900020084497814f009204a4003402180420334303805f0096001a011c003002a1dba00ec22d04fa02fa001c003003a11d448e401d803a006401184ff0379008e0018768803b000c00e401f8126016200ec0111271000e00e800d0032007c001401d8022007445c84ff0826007445440038032000c04983fb011603c2001c01900061aec0088777003a024c071800109b20fec04580651bce17bc2f486170c422fac20b8429085605fc018838f0052143a001c0110eee13fc00e800d0005007604980190116007427f84dd045a0fec26780230c6e0dfc00340238002008c27f84dd045a0fec30e8661085239ec175802703fa11d405640278172016c1be8d4d075d008e059861d043d007604583fb00221ddc0bd807e8033007427f80190e8e026401c874f08261d1200cc01500322142010c09300c9007600888588033004442c80930032026400e800d0da22224045806509fe11e423a887a803b024c27f805d109100662088005006a024c04c80191cf6198433185eb0c3e087c444808b00be222405880068033210c27f805d1079004e6d785970b4603e2007c15d0025) (q (ReplayFast.packedGroup 3 0xc00089328007004400c80010006001404580070e4e0304046870c800f006407180050002025c3b840058002253a001c019000200340018a2111ea037c107817b0b3a185c05189e48007003400c80030002001400387b7001208b46f18c29035620aa003c00d000a0064001808b000e05ec03a801900020234467400789fe003400c80010ebe19c4116801309b6378c73d8c291056039407081ef0cc2001c007837f07fe07e2004c0010015000e04c80250003000c0048015003e003400c80230006005c26c8001003a001c46c88e707b6143433085eb119a024c04140178006005c0088a12802f000c49880810006) (ReplayFast.packedGroup 0 0x4980150132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20777 : (runProg 6 (evenMask 217) (s20777,get4 s20777 0) p20777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h110 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s20777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5254,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1158 71),(R Z5782 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨(R Z268 u14 14),(R (R Z5372 u90 90) u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1579 u29 29),Z6889,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2843,(R Z4224 u109 109)⟩,⟨⟨Z546,(R (R (R Z5514 u29 29) u93 93) u112 112),Z546,Z546⟩,⟨Z1820,(R (R Z7446 u28 28) u80 80),Z1820,Z1820⟩,(R u62 (R u57 Z3129 57) 62),Z4845⟩,⟨⟨Z887,(R Z5616 u106 106),Z887,Z887⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7689 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3512,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5287 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1222,Z5856,Z1222,Z1222⟩,(R u116 Z2602 116),Z3789⟩,⟨⟨(R u71 Z325 71),(R Z5406 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6978,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z592,(R (R (R (R Z5535 u29 29) u93 93) u102 102) u112 112),Z592,Z592⟩,⟨(R u116 Z1854 116),Z7508,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3318,(R Z4887 u112 112)⟩,⟨⟨Z943,(R Z5666 u106 106),Z943,Z943⟩,⟨(R u107 Z2226 107),(R Z7742 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3570,(R (R Z5156 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5321 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,(R Z6801 u104 104),Z1341,Z1341⟩,Z2665,Z3860⟩,⟨⟨(R u71 Z361 71),(R Z5443 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),Z7091,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R (R Z4760 u84 84) u109 109)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7542,Z1928,Z1928⟩,Z3372,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩,⟨⟨Z1056,Z5703,Z1056,Z1056⟩,⟨Z2260,(R Z7765 u28 28),Z2260,Z2260⟩,Z3641,(R Z5192 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5344 u90 90) u109 109),Z166,Z166⟩,⟨(R u75 Z1381 75),Z6848,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2761,Z3882⟩,⟨⟨Z450,(R (R Z5481 u109 109) u112 112),Z450,Z450⟩,⟨(R (R Z1760 u102 102) u106 106),Z7316,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4806 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5588 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z7593 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,(R Z5098 u84 84)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z5741 u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2426 u43 43),Z7812,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3691,(R (R Z5223 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5261 u102 102) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1167 71),(R Z5833 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨(R u78 Z287 78),(R (R Z5377 u90 90) u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1589,Z6893,Z1589,Z1589⟩,Z2851,Z4364⟩,⟨⟨Z564,(R (R Z5519 u29 29) u93 93),Z564,Z564⟩,⟨Z1827,(R Z7457 u80 80),Z1827,Z1827⟩,Z3211,(R (R Z4852 u102 102) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5630 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),Z7697,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3522,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5294 u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1229 u84 84),Z6031,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2634 u52 52),Z3806⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6993 u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u57 Z2940 57),Z4511⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5540 u29 29) u93 93) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 Z1864 116),Z7518,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3326,Z4899⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5671 u106 106),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z7747 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3577,(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5329 u29 29) u90 90) u93 93) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),Z6810,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u120 (R u116 Z2698 116) 120),Z3864⟩,⟨⟨Z387,(R (R Z5454 u102 102) u106 106),Z387,Z387⟩,⟨(R u65 Z1701 65),Z7119,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z2966 57) 62),Z4772⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z5568 u29 29) u93 93) u112 112),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1945 u46 46),(R Z7557 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3380,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5713 u102 102) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u107 Z2277 107),(R Z7777 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3647,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5352 u90 90) u102 102),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1426,Z6856,Z1426,Z1426⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z462 u14 14),(R Z5489 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7359 u28 28),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u121 Z3057 121),(R (R (R Z4818 u29 29) u93 93) u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5598 u102 102) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),Z7598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3469,(R (R (R (R Z5105 u29 29) u84 84) u93 93) u106 106)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z5749 u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2451 u109 109) u112 112),Z3707,(R (R Z5229 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5267 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R Z5839 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2560,Z3775⟩,⟨⟨(R u7 Z314 7),(R (R Z5392 u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1601 u93 93),Z6897,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u120 Z2855 120),(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u75 Z575 75),(R (R (R Z5525 u29 29) u93 93) u112 112),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1836,(R (R Z7469 u80 80) u104 104),Z1836,Z1836⟩,(R Z3234 u64 64),(R Z4862 u106 106)⟩,⟨⟨Z917,(R Z5637 u112 112),Z917,Z917⟩,⟨(R u107 Z2216 107),Z7708,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3545,(R (R Z5142 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5301,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),(R (R Z6783 u28 28) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2642 116),Z3825⟩,⟨⟨(R u7 Z337 7),(R (R Z5425 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1659,Z7002,Z1659,Z1659⟩,(R u57 Z2944 57),(R Z4572 u106 106)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1894,(R (R Z7526 u28 28) u104 104),Z1894,Z1894⟩,Z3339,(R Z5060 u84 84)⟩,⟨⟨Z982,(R Z5688 u112 112),Z982,Z982⟩,⟨Z2242,(R Z7751 u28 28),Z2242,Z2242⟩,Z3613,(R (R Z5174 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1368,Z6835,Z1368,Z1368⟩,(R u120 (R u116 Z2709 116) 120),Z3874⟩,⟨⟨(R u65 Z422 65),(R Z5460 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R (R Z7132 u28 28) u104 104),Z1712,Z1712⟩,Z3018,(R (R (R Z4785 u29 29) u90 90) u93 93)⟩,⟨⟨Z778,(R (R Z5573 u29 29) u93 93),Z778,Z778⟩,⟨(R u7 Z1984 7),Z7574,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3386,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z1079,(R (R Z5727 u102 102) u109 109),Z1079,Z1079⟩,⟨Z2313,(R Z7788 u104 104),Z2313,Z2313⟩,Z3658,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5358 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6865,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u62 Z2780 62),(R Z4169 u84 84)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5495,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1788,(R Z7402 u80 80),Z1788,Z1788⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4822 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5603 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R Z7633 u28 28),Z2035,Z2035⟩,Z3489,(R (R (R Z5110 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2472,Z3713,(R Z5236 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5272 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1205 u56 56),(R Z5848 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2585,Z3782⟩,⟨⟨(R u71 Z320 71),(R (R Z5397 u90 90) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1605 u93 93),Z6950,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u120 Z2860 120),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R u75 Z582 75),(R (R Z5530 u29 29) u93 93),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R u116 Z1847 116),(R (R Z7479 u80 80) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3258 u125 125) u128 128),(R Z4877 u109 109)⟩,⟨⟨Z935,(R Z5658 u102 102),Z935,Z935⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z7737 u28 28),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,Z3564,(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6793,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u116 Z2646 116),Z3840⟩,⟨⟨(R u7 Z341 7),(R (R Z5430 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1674 1),Z7012,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2948 57),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1922 u102 102) u109 109),Z7532,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,Z3353,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R Z1044 u29 29),Z5694,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2256,(R (R Z7759 u28 28) u104 104),Z2256,Z2256⟩,Z3619,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5339 u29 29) u90 90) u93 93),Z161,Z161⟩,⟨Z1374,(R (R Z6843 u28 28) u104 104),Z1374,Z1374⟩,Z2740,Z3878⟩,⟨⟨(R u65 Z430 65),(R Z5467 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,Z7138,Z1729,Z1729⟩,(R u57 Z3029 57),(R Z4793 u90 90)⟩,⟨⟨Z783,(R (R Z5580 u29 29) u93 93),Z783,Z783⟩,⟨(R u7 Z1992 7),(R Z7589 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415,(R (R Z5094 u84 84) u109 109)⟩,⟨⟨Z1103,(R (R Z5734 u102 102) u112 112),Z1103,Z1103⟩,⟨Z2401,Z7799,Z2401,Z2401⟩,Z3672,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6885,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 Z2792 62),(R Z4192 u90 90)⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z5509 u29 29) u93 93),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u107 Z1799 107),(R (R Z7413 u28 28) u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u116 Z3106 116),(R Z4831 u112 112)⟩,⟨⟨Z877,(R (R Z5610 u106 106) u112 112),Z877,Z877⟩,⟨(R Z2054 u56 56),(R Z7678 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3501,(R (R Z5116 u84 84) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R Z5774 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2507,Z3737,(R Z5247 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5256,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1161 71),(R Z5788 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2535 121),Z3757⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1585,Z6890,Z1585,Z1585⟩,(R Z2848 u56 56),(R Z4228 u112 112)⟩,⟨⟨Z557,(R (R Z5515 u29 29) u93 93),Z557,Z557⟩,⟨Z1822,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1822,Z1822⟩,(R u62 (R u57 Z3130 57) 62),Z4847⟩,⟨⟨Z897,(R (R Z5625 u109 109) u112 112),Z897,Z897⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7692 u28 28) u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3515,(R (R Z5127 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5288 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1223 120),Z5859,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2611 u118 118) u122 122),Z3792⟩,⟨⟨(R u71 Z330 71),(R Z5407 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6982 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z4421⟩,⟨⟨(R Z598 u80 80),(R (R (R Z5536 u29 29) u93 93) u102 102),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u116 Z1858 116),(R Z7512 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3321,Z4889⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5667 u106 106),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R (R Z7743 u28 28) u104 104),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3572,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5322 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1352,Z6802,Z1352,Z1352⟩,(R u120 (R u116 Z2693 116) 120),Z3861⟩,⟨⟨(R u71 Z363 71),(R Z5444 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1695 65),(R Z7097 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R Z4762 u84 84)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5565 u29 29) u93 93) u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1930,(R Z7547 u104 104),Z1930,Z1930⟩,Z3373,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R Z1070 u93 93),Z5707,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2261,Z7769,Z2261,Z2261⟩,Z3642,(R Z5193 u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z5345 u90 90) u112 112),Z185,Z185⟩,⟨(R u75 Z1384 75),Z6849,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2764,Z3883⟩,⟨⟨Z456,(R Z5482 u109 109),Z456,Z456⟩,⟨(R Z1761 u102 102),(R Z7322 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z3048 121),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5590 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z7594 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3445,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1125 u118 118),(R Z5742 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2427 u43 43),(R Z7823 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3692,(R (R (R Z5224 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5262 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),(R Z5834 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2544 121),Z3762⟩,⟨⟨(R u78 Z290 78),(R (R Z5380 u90 90) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1597,Z6894,Z1597,Z1597⟩,(R u120 Z2852 120),(R (R (R Z4379 u29 29) u93 93) u102 102)⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R (R Z5521 u29 29) u93 93) u102 102),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1829,(R Z7458 u80 80),Z1829,Z1829⟩,Z3231,(R Z4853 u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z5632 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2159 u46 46),Z7698,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3524,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5296 u112 112),Z35,Z35⟩,⟨Z1235,(R Z6411 u28 28),Z1235,Z1235⟩,(R Z2635 u52 52),Z3821⟩,⟨⟨Z334,(R (R (R Z5421 u29 29) u93 93) u106 106),Z334,Z334⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6996 u28 28) u104 104),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u57 Z2941 57),(R (R Z4521 u102 102) u109 109)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5541 u29 29) u93 93) u102 102),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1866 u104 104),(R Z7522 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3328,Z4903⟩,⟨⟨Z971,(R Z5683 u109 109),Z971,Z971⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z7748 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3579,(R (R Z5171 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1364 u11 11) u28 28),Z6814,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u116 Z2700 116),Z3866⟩,⟨⟨(R u1 Z392 1),(R (R Z5457 u102 102) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),(R Z7128 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4774 u106 106)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5570 u29 29) u93 93) u112 112),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1950 u46 46),Z7561,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3382,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R Z1075 u93 93),(R (R Z5715 u102 102) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u107 Z2278 107),Z7778,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3649,(R (R Z5197 u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5353 u90 90) u106 106),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1427,(R Z6858 u104 104),Z1427,Z1427⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u78 Z477 78),(R Z5490 u112 112),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1765,(R Z7365 u104 104),Z1765,Z1765⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4819 u29 29) u93 93) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5600 u102 102) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),(R Z7600 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3471,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109)⟩,⟨⟨Z1129,(R Z5752 u102 102),Z1129,Z1129⟩,Z2459,Z3708,(R (R Z5231 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5269 u106 106) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),(R Z5842 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2581 u52 52),Z3776⟩,⟨⟨(R u7 Z315 7),(R (R Z5393 u90 90) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1602 u93 93),Z6898,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u120 Z2856 120),(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R u75 Z576 75),(R (R Z5526 u29 29) u93 93),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R Z1839 u52 52),(R Z7470 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3254,(R Z4863 u106 106)⟩,⟨⟨Z922,(R (R Z5653 u102 102) u106 106),Z922,Z922⟩,⟨(R u107 Z2217 107),(R Z7733 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3547,(R (R Z5144 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5302,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R Z6786 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2643 116),Z3830⟩,⟨⟨(R u7 Z338 7),(R (R Z5426 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1663 1),(R Z7004 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2945 57),(R Z4587 u106 106)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z5546 u29 29) u93 93) u106 106),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1897,(R Z7527 u28 28),Z1897,Z1897⟩,Z3341,(R Z5061 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5689 u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2253,(R Z7753 u28 28),Z2253,Z2253⟩,Z3614,(R (R Z5176 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1369,(R Z6839 u28 28),Z1369,Z1369⟩,(R u116 (R Z2716 u84 84) 116),Z3875⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5462 u102 102),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1723,(R Z7133 u28 28),Z1723,Z1723⟩,(R u57 Z3019 57),(R Z4787 u90 90)⟩,⟨⟨(R Z779 u14 14),(R (R Z5575 u29 29) u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1986 7),(R Z7578 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3388,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z1082,(R (R Z5728 u102 102) u109 109),Z1082,Z1082⟩,⟨(R Z2316 u46 46),(R Z7790 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3661,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5361 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6874 u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 Z2781 62),(R Z4172 u84 84)⟩,⟨⟨(R u75 Z525 75),Z5498,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R Z1790 u43 43),(R Z7403 u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5604 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,(R Z7648 u28 28),Z2041,Z2041⟩,Z3491,(R (R (R Z5111 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5770 u106 106) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2475 u46 46) u64 64),Z3715,(R Z5239 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5273 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1207 u56 56),(R Z5849 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2586 u52 52),Z3783⟩,⟨⟨(R u71 Z321 71),(R (R Z5398 u90 90) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1606,(R Z6961 u28 28),Z1606,Z1606⟩,Z2865,(R (R Z4404 u29 29) u93 93)⟩,⟨⟨Z586,(R (R Z5531 u29 29) u93 93),Z586,Z586⟩,⟨Z1848,(R Z7491 u28 28),Z1848,Z1848⟩,(R (R Z3259 u125 125) u128 128),(R Z4881 u109 109)⟩,⟨⟨Z938,(R Z5659 u102 102),Z938,Z938⟩,⟨(R u107 Z2223 107),(R Z7738 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3566,(R (R Z5152 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5315 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6796 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u116 Z2647 116),Z3854⟩,⟨⟨(R u7 Z342 7),(R Z5433 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1675 1),(R (R Z7072 u28 28) u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2955 121),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1923 u109 109),(R Z7534 u104 104),(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3355,(R Z5071 u84 84)⟩,⟨⟨Z1046,Z5697,Z1046,Z1046⟩,⟨Z2257,(R (R Z7760 u28 28) u104 104),Z2257,Z2257⟩,Z3620,(R Z5182 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5340 u90 90),Z162,Z162⟩,⟨(R u75 Z1375 75),(R Z6844 u28 28),(R u75 Z1375 75),(R u75 Z1375 75)⟩,Z2741,Z3879⟩,⟨⟨(R u65 Z431 65),(R Z5468 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1734,(R Z7140 u104 104),Z1734,Z1734⟩,(R u57 Z3031 57),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨Z811,(R (R Z5582 u29 29) u93 93),Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z7590 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3433,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z1105,(R (R Z5737 u102 102) u112 112),Z1105,Z1105⟩,⟨Z2404,(R Z7803 u104 104),Z2404,Z2404⟩,Z3675,(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5368 u90 90) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1553,(R Z6886 u80 80),Z1553,Z1553⟩,Z2825,Z4196⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1814 u67 67),(R Z7430 u80 80),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u116 Z3117 116),(R Z4838 u102 102)⟩,⟨⟨Z879,(R Z5612 u106 106),Z879,Z879⟩,⟨(R Z2055 u56 56),Z7682,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3505,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R u7 Z1146 7),(R Z5775 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2509 57),Z3739,(R Z5248 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5258 u102 102) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R (R Z5821 u109 109) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2538 121),Z3758⟩,⟨⟨Z270,(R (R (R Z5375 u90 90) u106 106) u112 112),Z270,Z270⟩,⟨Z1586,(R Z6891 u28 28),Z1586,Z1586⟩,(R Z2849 u56 56),(R Z4292 u90 90)⟩,⟨⟨Z559,(R (R Z5516 u29 29) u93 93),Z559,Z559⟩,⟨Z1823,(R (R Z7449 u28 28) u80 80),Z1823,Z1823⟩,(R u62 Z3181 62),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z909,(R Z5626 u109 109),Z909,Z909⟩,⟨Z2145,(R Z7693 u28 28),Z2145,Z2145⟩,Z3517,(R (R Z5128 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5290 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1224 120),Z5871,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2613,Z3801⟩,⟨⟨(R u71 Z331 71),(R Z5414 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1637,Z6983,Z1637,Z1637⟩,(R u57 Z2938 57),(R Z4485 u112 112)⟩,⟨⟨Z599,(R (R (R Z5537 u29 29) u93 93) u102 102),Z599,Z599⟩,⟨Z1859,Z7515,Z1859,Z1859⟩,Z3322,Z4896⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5668 u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z7744 u28 28),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3574,(R (R Z5167 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R Z6808 u28 28),Z1359,Z1359⟩,(R u116 Z2694 116),Z3862⟩,⟨⟨(R u71 Z366 71),(R Z5447 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1698 65),Z7098,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R Z4767 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5566 u29 29) u93 93) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,Z7548,Z1931,Z1931⟩,Z3375,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨Z1072,(R (R (R Z5709 u102 102) u106 106) u109 109),Z1072,Z1072⟩,⟨Z2262,(R Z7771 u104 104),Z2262,Z2262⟩,Z3644,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5346 u90 90),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u75 Z1386 75),(R Z6851 u104 104),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R Z2766 u118 118) u125 125),Z3886⟩,⟨⟨Z460,(R Z5486 u109 109),Z460,Z460⟩,⟨(R Z1762 u106 106),Z7339,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z3055 121),(R (R (R Z4815 u29 29) u93 93) u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5591 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7596 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3446,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z5746 u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2444 107),Z7837,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3694,(R (R (R Z5227 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5264 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),(R Z5837 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨(R Z296 u102 102),(R (R Z5381 u90 90) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1598,Z6895,Z1598,Z1598⟩,(R u120 Z2853 120),(R (R (R Z4380 u29 29) u93 93) u102 102)⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5522 u29 29) u93 93) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1831,(R Z7464 u80 80),Z1831,Z1831⟩,(R Z3232 u64 64),(R Z4854 u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5633 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),(R Z7700 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3525,(R (R (R Z5138 u84 84) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),(R Z6555 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2637 u52 52),Z3823⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6997 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2942 57),(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5543 u29 29) u93 93) u106 106) u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1871,(R Z7523 u28 28),Z1871,Z1871⟩,Z3333,(R Z5058 u84 84)⟩,⟨⟨Z973,(R Z5685 u109 109),Z973,Z973⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R Z7749 u28 28) u104 104),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3610,(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1365 u11 11) u28 28),Z6825,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,(R u120 (R u116 Z2703 116) 120),Z3868⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5458 u102 102),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u65 Z1704 65),(R Z7129 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4776 u109 109)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5571 u29 29) u93 93) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1977,Z7563,Z1977,Z1977⟩,Z3384,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z1076,(R (R Z5716 u102 102) u106 106),Z1076,Z1076⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7782 u104 104),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3651,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5356 u90 90) u112 112),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1430,Z6859,Z1430,Z1430⟩,(R Z2771 u125 125),(R Z4143 u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5492 u112 112),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1768,Z7366,Z1768,Z1768⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5601 u102 102) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),Z7601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472,(R (R (R (R Z5108 u29 29) u84 84) u93 93) u112 112)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5762 u106 106) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2461,Z3710,(R (R Z5233 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5270 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,(R Z5845 u112 112),Z1182,Z1182⟩,(R Z2582 u52 52),Z3778⟩,⟨⟨(R u7 Z317 7),(R (R Z5395 u90 90) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1603 u93 93),Z6900,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u120 Z2858 120),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u75 Z580 75),(R (R Z5527 u29 29) u93 93),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1844 u52 52),(R Z7475 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3255,(R Z4864 u106 106)⟩,⟨⟨Z924,(R (R Z5656 u102 102) u112 112),Z924,Z924⟩,⟨(R u107 (R u75 Z2219 75) 107),(R Z7734 u28 28),(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,Z3550,(R (R Z5146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z6788 u80 80) u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u116 Z2644 116),Z3833⟩,⟨⟨(R u7 Z339 7),(R (R Z5427 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1666 1),Z7005,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),(R Z4668 u112 112)⟩,⟨⟨Z705,(R (R (R Z5547 u29 29) u93 93) u106 106),Z705,Z705⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z7528 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3351,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5691 u112 112),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2254,(R (R Z7754 u28 28) u104 104),Z2254,Z2254⟩,Z3615,(R (R Z5177 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u75 Z1370 75),(R Z6840 u28 28),(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2719,Z3876⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5463 u102 102),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1724,(R Z7134 u28 28),Z1724,Z1724⟩,(R u57 Z3020 57),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R Z780 u14 14),(R (R Z5576 u29 29) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1987 7),Z7584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3390,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩,⟨⟨Z1088,(R (R Z5730 u102 102) u109 109),Z1088,Z1088⟩,⟨(R Z2318 u46 46),Z7791,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3663,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5362 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6878,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u62 Z2789 62),(R Z4176 u84 84)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z5502,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R Z1791 u43 43),(R Z7408 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨Z864,(R Z5606 u102 102),Z864,Z864⟩,⟨Z2052,(R Z7649 u28 28),Z2052,Z2052⟩,Z3498,(R (R (R Z5113 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5772 u106 106) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2477 u46 46) u64 64),Z3733,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5275 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1212 120),(R Z5852 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u116 Z2589 116),Z3786⟩,⟨⟨(R u71 Z322 71),(R (R Z5401 u90 90) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1614,Z6962,Z1614,Z1614⟩,Z2866,(R (R Z4408 u29 29) u93 93)⟩,⟨⟨Z587,(R (R (R (R Z5532 u29 29) u93 93) u102 102) u106 106),Z587,Z587⟩,⟨(R u116 Z1852 116),Z7497,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z3260 u125 125) u128 128),(R Z4884 u112 112)⟩,⟨⟨Z940,(R Z5661 u102 102),Z940,Z940⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z7740 u28 28),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,Z3568,(R (R Z5153 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5316 u90 90) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1312 u28 28),Z6798,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u116 Z2648 116),Z3858⟩,⟨⟨(R u7 Z343 7),(R Z5435 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),Z7086,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),(R Z4755 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z7535,Z1925,Z1925⟩,Z3357,(R Z5072 u84 84)⟩,⟨⟨(R Z1049 u29 29),Z5698,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2258,(R (R Z7762 u28 28) u104 104),Z2258,Z2258⟩,Z3633,(R Z5186 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5341 u90 90) u102 102),Z163,Z163⟩,⟨(R u75 Z1377 75),(R Z6845 u28 28),(R u75 Z1377 75),(R u75 Z1377 75)⟩,Z2757,Z3880⟩,⟨⟨Z440,(R Z5469 u106 106),Z440,Z440⟩,⟨Z1735,Z7141,Z1735,Z1735⟩,(R u57 Z3033 57),(R Z4803 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5586 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z7591 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3439,(R Z5096 u84 84)⟩,⟨⟨Z1108,(R Z5738 u102 102),Z1108,Z1108⟩,⟨Z2409,Z7804,Z2409,Z2409⟩,Z3689,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5369 u90 90) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1560,Z6887,Z1560,Z1560⟩,Z2836,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1818,(R Z7435 u80 80),Z1818,Z1818⟩,(R (R Z3120 u122 122) u128 128),(R Z4839 u106 106)⟩,⟨⟨Z882,(R Z5613 u106 106),Z882,Z882⟩,⟨Z2083,Z7684,Z2083,Z2083⟩,Z3506,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R u7 Z1148 7),(R Z5778 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2512 57),Z3750,(R Z5251 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5260 u102 102) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R (R Z5822 u109 109) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨(R Z271 u14 14),(R (R Z5376 u90 90) u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1588,Z6892,Z1588,Z1588⟩,(R Z2850 u56 56),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z561,(R (R Z5517 u29 29) u93 93),Z561,Z561⟩,⟨Z1825,(R (R Z7456 u80 80) u104 104),Z1825,Z1825⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5627 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2151,(R Z7694 u28 28),Z2151,Z2151⟩,Z3519,(R (R Z5131 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5292 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1228 120),Z6029,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2632,Z3805⟩,⟨⟨(R u71 Z332 71),(R (R Z5419 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6992 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2939 57),(R Z4487 u112 112)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5538 u29 29) u93 93) u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u116 Z1860 116),(R Z7517 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3325,Z4897⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5670 u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u107 Z2232 107),(R Z7745 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3575,(R (R Z5168 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1362 u11 11) u28 28),Z6809,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,(R u120 (R u116 Z2697 116) 120),Z3863⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5452,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u65 Z1700 65),Z7114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4768 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5567 u29 29) u93 93) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,Z7553,Z1937,Z1937⟩,Z3378,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨(R Z1073 u93 93),(R (R Z5712 u102 102) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u107 Z2276 107),Z7772,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3645,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5347 u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1389,Z6852,Z1389,Z1389⟩,(R (R Z2767 u118 118) u125 125),Z3997⟩,⟨⟨(R Z461 u14 14),(R Z5488 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7358 u28 28),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4816 u29 29) u93 93) u106 106)⟩,⟨⟨(R u65 Z845 65),Z5596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),Z7597,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3447,(R (R (R (R Z5104 u29 29) u84 84) u93 93) u102 102)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z5748 u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2446 107),(R Z7845 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3696,(R (R (R Z5228 u29 29) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5266 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R Z5838 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2551 121),Z3764⟩,⟨⟨(R u7 Z303 7),(R (R Z5391 u90 90) u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1600 u93 93),(R Z6896 u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 Z2854 120),(R (R (R Z4383 u29 29) u93 93) u106 106)⟩,⟨⟨(R u75 Z574 75),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1833,(R Z7465 u80 80),Z1833,Z1833⟩,(R Z3233 u64 64),(R Z4857 u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5636 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2162 u46 46),Z7701,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3534,(R (R (R Z5140 u84 84) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5299,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1245 57),Z6713,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u116 Z2640 116),Z3824⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5424 u29 29) u93 93) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7001,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u57 Z2943 57),(R Z4548 u102 102)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R (R Z5544 u29 29) u93 93) u106 106) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1879,(R Z7524 u28 28),Z1879,Z1879⟩,Z3337,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨Z976,(R Z5686 u109 109),Z976,Z976⟩,⟨(R u107 Z2236 107),(R Z7750 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3611,(R (R Z5173 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5333 u29 29) u90 90) u93 93) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z6829 u28 28),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,(R u120 (R u116 Z2704 116) 120),Z3873⟩,⟨⟨(R u65 Z421 65),(R Z5459 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1706,(R Z7130 u28 28),Z1706,Z1706⟩,(R u62 (R u57 Z2972 57) 62),Z4778⟩,⟨⟨Z777,(R (R Z5572 u29 29) u93 93),Z777,Z777⟩,⟨(R u7 Z1981 7),(R Z7568 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3385,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1077,(R (R Z5726 u102 102) u109 109),Z1077,Z1077⟩,⟨Z2310,(R Z7787 u104 104),Z2310,Z2310⟩,Z3656,(R (R Z5200 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5357 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1439,(R Z6864 u104 104),Z1439,Z1439⟩,(R u62 Z2777 62),(R Z4168 u84 84)⟩,⟨⟨(R u75 Z522 75),Z5494,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1787 u43 43),(R (R Z7401 u28 28) u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3071,(R (R Z4821 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5602 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2024 u104 104),(R Z7623 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3475,(R (R (R Z5109 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5766 u106 106) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2463,Z3712,(R (R Z5234 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5271 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R Z5846 u112 112),Z1193,Z1193⟩,(R Z2584 u52 52),Z3780⟩,⟨⟨(R u71 Z318 71),(R (R Z5396 u90 90) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1604,(R Z6949 u28 28),Z1604,Z1604⟩,(R u120 Z2859 120),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R u75 Z581 75),(R (R Z5528 u29 29) u93 93),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1846,(R Z7476 u80 80),Z1846,Z1846⟩,Z3257,(R Z4866 u106 106)⟩,⟨⟨Z926,(R Z5657 u102 102),Z926,Z926⟩,⟨(R u107 Z2220 107),(R (R Z7736 u28 28) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3563,(R (R Z5147 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5309,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,(R Z6789 u80 80),Z1296,Z1296⟩,(R u116 Z2645 116),Z3835⟩,⟨⟨(R u7 Z340 7),(R (R Z5429 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1672 1),Z7006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),(R Z4751 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5549 u29 29) u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1921 u102 102) u109 109),Z7531,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,Z3352,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨Z1023,(R Z5692 u112 112),Z1023,Z1023⟩,⟨Z2255,(R Z7755 u28 28),Z2255,Z2255⟩,Z3616,(R Z5178 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5338 u29 29) u90 90) u93 93),Z141,Z141⟩,⟨(R u75 Z1373 75),(R Z6841 u28 28),(R u75 Z1373 75),(R u75 Z1373 75)⟩,Z2735,Z3877⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5466 u106 106) u112 112),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1726,Z7137,Z1726,Z1726⟩,(R u57 Z3022 57),(R (R Z4792 u90 90) u112 112)⟩,⟨⟨(R Z782 u14 14),(R (R Z5579 u29 29) u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u7 Z1990 7),(R Z7588 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3412,(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5731 u102 102) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2320 u46 46),(R Z7798 u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3670,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1445 u84 84),Z6880,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u62 Z2790 62),(R Z4184 u84 84)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5508,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u107 Z1796 107),(R Z7410 u80 80),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4830 u109 109)⟩,⟨⟨Z875,(R (R Z5609 u106 106) u109 109),Z875,Z875⟩,⟨(R Z2053 u56 56),Z7674,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3500,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5773 u106 106) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2480 u46 46) u64 64),Z3735,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5285 u109 109) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1217 120),Z5855,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u116 Z2590 116),Z3787⟩,⟨⟨(R u71 Z324 71),(R (R Z5402 u90 90) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2877,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z588,(R (R (R (R Z5534 u29 29) u93 93) u102 102) u109 109),Z588,Z588⟩,⟨Z1853,(R Z7502 u28 28),Z1853,Z1853⟩,(R Z3263 u125 125),(R Z4885 u112 112)⟩,⟨⟨Z942,(R Z5662 u102 102),Z942,Z942⟩,⟨(R u107 (R u75 Z2225 75) 107),(R Z7741 u28 28),(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,Z3569,(R (R Z5155 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5317 u90 90) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6799,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u116 Z2649 116),Z3859⟩,⟨⟨(R u7 Z344 7),Z5437,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),Z7088,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4756 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5562 u29 29) u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1927,Z7539,Z1927,Z1927⟩,Z3359,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z1053,Z5700,Z1053,Z1053⟩,⟨Z2259,(R Z7763 u28 28),Z2259,Z2259⟩,Z3635,(R Z5188 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5342 u90 90) u106 106),Z164,Z164⟩,⟨(R u75 Z1379 75),(R Z6847 u28 28),(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2758,Z3881⟩,⟨⟨Z444,(R Z5471 u106 106),Z444,Z444⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7158 u104 104),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u121 Z3045 121),(R Z4805 u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5587 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3441,(R Z5097 u84 84)⟩,⟨⟨Z1114,(R Z5739 u102 102),Z1114,Z1114⟩,⟨Z2411,(R Z7808 u104 104),Z2411,Z2411⟩,Z3690,Z5218⟩⟩,⟨⟨⟨Z247,(R (R Z5371 u90 90) u102 102),Z247,Z247⟩,⟨(R Z1574 u29 29),Z6888,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2842,(R Z4216 u106 106)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1819,(R (R Z7444 u28 28) u80 80),Z1819,Z1819⟩,(R u62 (R u57 Z3125 57) 62),Z4843⟩,⟨⟨Z884,(R Z5615 u106 106),Z884,Z884⟩,⟨(R u57 Z2089 57),(R Z7688 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3509,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨(R u7 Z1149 7),(R Z5779 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2515 57),Z3754,Z5252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20777 ok20777)
