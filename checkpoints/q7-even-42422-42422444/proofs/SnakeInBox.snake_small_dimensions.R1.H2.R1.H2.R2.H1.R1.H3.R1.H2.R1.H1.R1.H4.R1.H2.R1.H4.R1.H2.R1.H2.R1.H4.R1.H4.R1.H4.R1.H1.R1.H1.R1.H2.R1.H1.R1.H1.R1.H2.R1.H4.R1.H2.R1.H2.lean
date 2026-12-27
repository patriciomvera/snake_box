import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s33480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 1417349) (lf 918834384642424856) (lf 1417349) (lf 1417349)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7453151213295266594824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 117656804573195) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 6863008536317934354460) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 8486511182484352008250) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792527724592) (lf 828753600296828940) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3422740499) (lf 837769595577647158) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 12214255656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 9150666034429723279432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 7453367393773962166294) (lf 2105581) (lf 2105581))) (node (node (lf 12550627475) (lf 1026937272333533268) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299262110) (lf 8486322023603420708908) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 8855464099248444571744) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 882809985938522174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1026930672914726936) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 112162400469046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664420122824) (lf 828759097586614280) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 81000834017446539126980612) (lf 125353654517784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 8855301932278463594524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 101164465651724) (lf 811059) (lf 811059))) (node (node (lf 10182728842672787832836) (lf 12214951990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 1116998268757737512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 8486511192379956658252) (lf 16577650839) (lf 16577650839)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 14832345237) (lf 1026943869403299936) (lf 14832345237) (lf 14832345237)) (node (lf 17248559281) (lf 7896071249239915102252) (lf 17248559281) (lf 17248559281)) (node (lf 193520556818512) (lf 9150666049822886068324) (lf 193520556818512) (lf 193520556818512)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 123152416636952) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 125356540198966) (lf 13490512009) (lf 13490512009)) (node (lf 7584194661) (lf 8191237149027105013768) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187979) (lf 10470088732) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 954848890023739420) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 8855464081656258527296) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 7305703368091958116372) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 12886007872) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 1035944469373550632) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950537) (lf 8265105231896812109908) (lf 16711950537) (lf 16711950537)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 918828889097732140) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 81371712847892) (lf 15369789603) (lf 15369789603)) (lf 3375425))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 11068532865974057410572) (lf 1008892084880736284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388921869) (lf 109963645616186) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7305577262904345001996) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 819749699241558060) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 819749693805658152) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 8412670170690432434248) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 828747003898052630) (lf 2040055) (lf 2040055))) (node (node (lf 1261021641035644936) (lf 13422911560) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244511) (lf 1080989262411497512) (lf 35738356244511) (lf 35738356244511)) (node (lf 120960373571738) (lf 126458065109076) (lf 120960373571738) (lf 120960373571738)) (node (lf 3424537) (lf 1071961177267748926) (lf 3424537) (lf 3424537))) (node (node (lf 123158188490896) (lf 837755296490422296) (lf 123158188490896) (lf 123158188490896)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 3408201)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 918836583665713176) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 102266795671606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 828744803935240200) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 94560952975371) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 7896026204447548293148) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 7010528436916257636364) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1026922976333217832) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 8265096220299510841420) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018097) (lf 1071939182068891670) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069845) (lf 1117009264881107028) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441187619047702576) (lf 100067101294636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690001951) (lf 126458870415456) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375401) (lf 909835981749305414) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 963882476215304216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 954863183674900534) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549855944) (lf 855785093397463048) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 112710479093893) (lf 131950455947288) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688745) (lf 7822320292945868685340) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 8855392024062220468288) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 891789697402585100) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670547) (lf 102263910383674) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1026930672914726952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 123158993305676) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8855301941074556616748) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 15435907174) (lf 17248821471) (lf 17248821471)) (lf 3359031))) (node (node (node (lf 1122437) (lf 3408241) (lf 1122437) (lf 1122437)) (node (lf 783720904639398026) (lf 15301640216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646729) (lf 12214681654) (lf 1646729) (lf 1646729)) (node (lf 7315693613) (lf 8191246156226359771144) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 102258474024971) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 9150548916650155622428) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 1116998268758081600) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 101165002522644) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 918844284475113544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454634) (lf 14227767336) (lf 104466155454634) (lf 104466155454634)) (node (lf 136353804878024) (lf 9150548947436481200212) (lf 136353804878024) (lf 136353804878024)) (node (lf 3293455) (lf 101166881570864) (lf 3293455) (lf 3293455))) (node (node (lf 12953313437) (lf 1106026) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021443) (lf 7896161321232462676012) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 101166210834470) (lf 1876069) (lf 1876069)) (lf 3506497))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 10469310492) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947140) (lf 918836585679126586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143398363182) (lf 8781316788803793485836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 900814492534374444) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 954857684640038952) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 963880278534307912) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018041) (lf 828755799991205910) (lf 17249018041) (lf 17249018041))) (node (node (lf 85231410240267290920763402) (lf 1008918476045942860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 131948912394280) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 131955623329876) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 999906881764573252) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 94560953106456) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342661) (lf 1035922479409578028) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 828739306377019400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 12482723864) (lf 56628003282983) (lf 56628003282983)) (node (lf 118210990497987) (lf 7822320307239519846454) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504023753) (lf 7305604282303086018568) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155211) (lf 112159246352408) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8412553052910864777244) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 126456320278586) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 8191120057635816423436) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161207443) (lf 1026920779659116598) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1116994970222805032) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038163) (lf 8855392030659290234956) (lf 14967038163) (lf 14967038163)) (node (lf 17248952513) (lf 828759098794573850) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663780156267462668) (lf 1026938372113596502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691389105) (lf 8486340038001930223660) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321431) (lf 9150666047623862812768) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 8781650087062056714310) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 162730472685576) (lf 1008922871206674456) (lf 162730472685576) (lf 162730472685576)) (node (lf 1477224663142154308) (lf 963870382929657910) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288176133265261609034) (lf 101164197216264) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7526974222789667537028) (lf 85764591550475) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416572945) (lf 9150485866255372320796) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434569) (lf 8855401031261475225664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 675621313334919188) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 12483387450) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 1026932871938015272) (lf 136352328261814) (lf 136352328261814)) (node (lf 14430150857) (lf 125358016593996) (lf 14430150857) (lf 14430150857)) (node (lf 3260681) (lf 1071957877524906022) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 125351439925255) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 900814490588217388) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 16643981418) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 868376) (lf 1417261) (lf 1417261)) (node (lf 12175328513094859710474) (lf 8412580091001303466042) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175177901) (lf 5534689831825006821388) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 117656804573224) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497320592) (lf 1026906484061798428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933443) (lf 136352327729216) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 882786896194338836) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 1008916276754251848) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575931) (lf 1026943867054456872) (lf 4362575931) (lf 4362575931)) (node (lf 14967087259) (lf 1008922871877861460) (lf 14967087259) (lf 14967087259)) (node (lf 3227925) (lf 7305793455477668479024) (lf 3227925) (lf 3227925))) (node (node (lf 15100780689) (lf 16107233392) (lf 15100780689) (lf 15100780689)) (node (lf 55531042086981) (lf 8855392013067104190508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345246266892356) (lf 104465953628222) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906250925) (lf 7379472334386467536924) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871749) (lf 8486457139288823463994) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 7453160222693544607756) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 11879456909) (lf 11879456909)) (node (lf 1515669) (lf 1116987273641295912) (lf 1515669) (lf 1515669)) (node (lf 12544308434414017740820) (lf 123158724870216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 891813891356016662) (lf 1007725) (lf 1007725))) (node (node (lf 87421711769747) (lf 112159515033676) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405471) (lf 16107044904) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 8855464093750886432854) (lf 6241755165) (lf 6241755165)) (node (lf 3326235) (lf 999907981276201030) (lf 3326235) (lf 3326235))) (node (node (lf 1859747) (lf 327704) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 1116987273641803820) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 630578719991365640) (lf 15504007367) (lf 15504007367)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 12885426200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 8265060179407863906358) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081637) (lf 747672310303211528) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155085) (lf 117656804573208) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 8855337980866691924032) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 792710505600253964) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 100064887128118) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1008911876090232872) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716439) (lf 8486466156383682871372) (lf 16577716439) (lf 16577716439)) (node (lf 3187075) (lf 7453340374375221149722) (lf 3187075) (lf 3187075))) (node (node (lf 14832345243) (lf 1080981567373705302) (lf 14832345243) (lf 14832345243)) (node (lf 17248559295) (lf 102266124582956) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926440472734) (lf 126459138850916) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 14227767320) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 8855446061760190873654) (lf 13490512069) (lf 13490512069)) (node (lf 7584194667) (lf 7305766411889671651336) (lf 7584194667) (lf 7584194667))) (node (node (lf 253963) (lf 1026906486276390940) (lf 253963) (lf 253963)) (node (lf 91882494649641645491191824) (lf 918820093004709916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 30238247673875) (lf 1008911878707740736) (lf 30238247673875) (lf 30238247673875)) (node (lf 32439015923739) (lf 13690830888) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711868617) (lf 13691076684) (lf 16711868617) (lf 16711868617)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 1564831) (lf 1080989264223535204) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 7822338316140471222316) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 101164197519368) (lf 6913024067) (lf 6913024067)) (lf 3244351))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 11068532865974057410602) (lf 819740897712603164) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13893198019) (lf 9150449853951027707962) (lf 13893198019) (lf 13893198019)) (node (lf 1080994217999302828) (lf 6493920523659648335884) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695903) (lf 131950455947304) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1116978477548781596) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 8486421118188385828936) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 8781541973183208931348) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 963870386419851398) (lf 109960491778120) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 1117015860944044072) (lf 4362575901) (lf 4362575901)) (node (lf 14161633435) (lf 8855464092651374805076) (lf 14161633435) (lf 14161633435)) (node (lf 3227927) (lf 891817192172601406) (lf 3227927) (lf 3227927))) (node (node (lf 123155906789520) (lf 16644104312) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926681115941660810297348) (lf 1008900881645305900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 12349038672) (lf 15906676933) (lf 15906676933)) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 9059893259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 774704904928591900) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 116560715481146) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1008906378532012072) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 126457259802696) (lf 14295916693) (lf 14295916693)) (node (lf 893021) (lf 1071957876451164182) (lf 893021) (lf 893021))) (node (node (lf 10537361555) (lf 13690830859) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309471) (lf 7379517379178834346028) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810589) (lf 14362165334) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 122058139484240) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 954857684640038936) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 136350985551916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 828743704423596040) (lf 16040911015) (lf 16040911015)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 1876141) (lf 954863182198259736) (lf 1876141) (lf 1876141)) (node (lf 56630687899719) (lf 8412553067204515938358) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 666607517010395144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 109960357789828) (lf 123154362793995) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 7379517370382741323804) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 1008908578226700346) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 7453232280287582666764) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 864793387331960872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 131954818023496) (lf 1761367) (lf 1761367)) (node (lf 2105565) (lf 882787995705966614) (lf 2105565) (lf 2105565))) (node (node (lf 6862900449933387776138) (lf 1035944471588290644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 819749697295401004) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 125359358771296) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 891817185193279550) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 1080973869248479256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489772093574) (lf 8265096208204882935862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136355549855972) (lf 7231916385199915925512) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 112710479126669) (lf 126452897726488) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 9150449837458353291292) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 9150503900445091135552) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 999900281742016524) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 900822189384204346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 12885426216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 1008918473831350348) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 828759099599880230) (lf 3482023) (lf 3482023))) (node (node (lf 14832345229) (lf 1035951068658057312) (lf 14832345229) (lf 14832345229)) (node (lf 1153027620231119024) (lf 8412580083304722071596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 193520556802128) (lf 131956697071716) (lf 193520556802128) (lf 193520556802128)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 1080987063388209176) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646789) (lf 1035927976967716918) (lf 1646789) (lf 1646789)) (node (lf 7584194637) (lf 8781532959386884407304) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187975) (lf 10469212171) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 8855392004271011168284) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 9150611986836148224064) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 792714903646765076) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 12885426187) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 116555346772008) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867253227720) (lf 8412679184486756958292) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3211535) (lf 882806693846089776) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 15435874315) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8855355984270085161004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 81372115501076) (lf 15504007363) (lf 15504007363)) (lf 3408193))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 11879686315) (lf 1026906483658653724) (lf 11879686315) (lf 11879686315)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 7453151215494289850380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 837764092583575592) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 8486457146985404858440) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 7010456384819777716246) (lf 16712130745) (lf 16712130745))) (node (node (lf 153933305790472) (lf 954875280248963148) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356211759) (lf 15301640232) (lf 35738356211759) (lf 35738356211759)) (node (lf 122059885199514) (lf 1080980466318524500) (lf 122059885199514) (lf 122059885199514)) (node (lf 3490073) (lf 891820490707484740) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 918820090991050776) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 8855464070661142249516) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 5682227753418909384712) (lf 56631493189671) (lf 56631493189671)) (lf 3490121)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 954865381221548056) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821735768226848774) (lf 7379562420672666271798) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 7231799291609604079624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 100064618266648) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8412535038512355262492) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1026922976736215098) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 7305676342096147333132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161191059) (lf 954863185889493046) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1035930175722176552) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672326) (lf 8412670172889455689804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018081) (lf 828753601236353050) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 14228185172) (lf 33537050976269) (lf 33537050976269)) (node (lf 175926223028284) (lf 7084387488397454164012) (lf 175926223028284) (lf 175926223028284)) (node (lf 12913153249393488019486) (lf 1080987063388291168) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457321) (lf 8191264204709729747014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1008918473160097816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549839560) (lf 882806691161735176) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 112711552835717) (lf 136348502523928) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 8265042150715703230492) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770998051014) (lf 116561118134336) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 1080966172666970123) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 13422362664) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 1026932872340865100) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 15033491552) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150449846254446313516) (lf 5033746499) (lf 5033746499)) (node (lf 1843423) (lf 131956831289446) (lf 1843423) (lf 1843423)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 837765199746654346) (lf 1117019159478976536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 131953610063926) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8781541966586139164680) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 105562444922920) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 117658213859356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461298454544) (lf 12885770304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130775) (lf 999900282278887444) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 954873081225707592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 117654858416168) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354475983048) (lf 117661971955796) (lf 136354475983048) (lf 136354475983048)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 15100797085) (lf 868363) (lf 15100797085) (lf 15100797085)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 101166881873968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522881))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (node (lf 15906218155) (lf 6715389547731715719196) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 7896161328929044070458) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 6272568601973985820684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 900814488306286603) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 963864884028997672) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 117661166649416) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039993) (lf 828759098526138390) (lf 2039993) (lf 2039993))) (node (node (lf 10404098780955983101962) (lf 1026932874555457612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732412989545260630046) (lf 136347495776296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 136353669906516) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 1071964475802632260) (lf 3244315) (lf 3244315))) (node (node (lf 1368227) (lf 105557411561496) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 8855473077860397006892) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 954868679756480536) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007083520195) (lf 109963377180726) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712081639) (lf 828753600028393480) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269899) (lf 112159514787864) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 837755299711893532) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 12483117114) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 7231916387398939181068) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 1026920779927552054) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 12482723880) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134471) (lf 116561923440716) (lf 14430134471) (lf 14430134471)) (node (lf 17248821441) (lf 855785094605422618) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020038557708) (lf 1035945571099918422) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575609) (lf 837764095804915756) (lf 12953575609) (lf 12953575609)) (node (lf 15101321423) (lf 131956428636256) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 999910174259544138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 1026937269984591896) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1477220814650114056) (lf 117659958689846) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 109412288176133265261609002) (lf 999900281473581064) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 819740903416971292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 109961632350236) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 117660629778496) (lf 62128917192783) (lf 62128917192783)) (node (lf 135255098540210) (lf 7305604288900155785236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295408773) (lf 900825483422728203) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 112157300195368) (lf 1531963) (lf 1531963)) (node (lf 16711868629) (lf 126457528238156) (lf 16711868629) (lf 16711868629)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 125351439925259) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8855337969871575646252) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 136355548954736) (lf 6913040483) (lf 6913040483)) (lf 3440955))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 16107044888) (lf 33538393350187) (lf 33538393350187)) (node (lf 12175328513094792527882) (lf 8486367067296275890234) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 123154362794024) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 125354795368476) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5704933395) (lf 7822338331533634011208) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 7453376399873705295892) (lf 16577650871) (lf 16577650871))) (node (node (lf 819742003734659206) (lf 1026930675263766600) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124077) (lf 1035951066443415592) (lf 4094124077) (lf 4094124077)) (node (lf 14832787659) (lf 8855446078252865290324) (lf 14832787659) (lf 14832787659)) (node (lf 3277077) (lf 882802289357127728) (lf 3277077) (lf 3277077))) (node (node (lf 15101075613) (lf 16107044875) (lf 15101075613) (lf 15101075613)) (node (lf 55531042021381) (lf 116559775957036) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789637) (lf 108864000139334) (lf 15369789637) (lf 15369789637)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218125) (lf 7527046286976412385308) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 954865382698156090) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 675616915288408076) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187977) (lf 94565113888775) (lf 1187977) (lf 1187977)) (node (lf 12349489300) (lf 11543085096) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726246480931749908) (lf 8486529204579442917448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007709) (lf 909828289865531414) (lf 1007709) (lf 1007709))) (node (node (lf 102815008792731) (lf 1080976069815566412) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372719) (lf 16643981352) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843421) (lf 125358687682646) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 1071965575314260038) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 819749693805658136) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 11543593004) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 5534689829625983565832) (lf 15504007335) (lf 15504007335)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 918844280247222296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 8412634131997808754742) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112393) (lf 828755799051681800) (lf 16175112393) (lf 16175112393))) (node (node (lf 42334217805837) (lf 123154362794008) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7527136358968959959068) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9150485886046581620800) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 855785093665898508) (lf 1007715) (lf 1007715))) (node (node (lf 46730922074131) (lf 1080963975187660854) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505322647) (lf 1026926274868150312) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038103) (lf 963882477557563468) (lf 14967038103) (lf 14967038103)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526449) (lf 7379562415175108132908) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1080989262411546724) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 117654858416152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 9150593966940080570422) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742821) (lf 855758701360300040) (lf 7315742821) (lf 7315742821))) (node (node (lf 385055) (lf 1035913685262712860) (lf 385055) (lf 385055)) (node (lf 91882494649641645491159056) (lf 8855355975473992138780) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843418129) (lf 123158187999296) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 747678907372978196) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 1026926277485690944) (lf 47830433718291) (lf 47830433718291)) (node (lf 94905178124558541550665770) (lf 963886874261880872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101239497) (lf 9150666036628746534988) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 101166478917674) (lf 3244301) (lf 3244301))) (node (node (lf 1826975) (lf 15301640203) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 7896125292435443646508) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 666609718516678668) (lf 6913024035) (lf 6913024035)) (lf 3277119))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 11068532859376786292748) (lf 837755296490520604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 927853687049044106) (lf 105565599039546) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 1105960) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 10469851164) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 918844282260521032) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 909808493958610964) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026205551422750854) (lf 1080973870792310856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 15033172008) (lf 4094009373) (lf 4094009373)) (node (lf 122060556353738) (lf 9150611997831264501844) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079))) (node (node (lf 123158188507292) (lf 16643981323) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342723) (lf 8855446056262632734764) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941733) (lf 122058139672670) (lf 1941733) (lf 1941733)) (lf 3260743))) (node (node (node (lf 79791760605869320014209030) (lf 9060024331) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 8855401027962940342330) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 7231817308207136849932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1026920777309929512) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804037) (lf 1080973869248757832) (lf 14832804037) (lf 14832804037)) (node (lf 892989) (lf 7305766419586253045782) (lf 892989) (lf 892989))) (node (node (lf 12550643867) (lf 963886877550231636) (lf 12550643867) (lf 12550643867)) (node (lf 7084410014100092207262) (lf 7527091331768779194412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305045) (lf 131955757547606) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 130854232637520) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 1026915279751708696) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 7084387493895012302902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 7010429355525432049672) (lf 16577781959) (lf 16577781959)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 1876101) (lf 1026920777309929496) (lf 1876101) (lf 1876101)) (node (lf 56630687883331) (lf 837769593363054646) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 8191020976244990836744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 109960827576452) (lf 1105931) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 7527091322972686172188) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 8855446063959214129210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 6494019602851450667020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 954865381221548072) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 136352864600136) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 891795194960723990) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 116555346771979) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 8855256905078282829868) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 1035951066711900256) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8191246189211708604484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 13422362648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8412670160794827784246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239816) (lf 7305703361494888349704) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 112711552868493) (lf 126453166161944) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365801) (lf 105563585773596) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 8412670166292385923136) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 1071957875780075532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981044251920580612) (lf 918836587893719098) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 918844280247222312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 8855446073854818779212) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 123154631311456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 8486367059599694495788) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 136354743648356) (lf 15101321437) (lf 15101321437)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649251) (lf 125351439925272) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490495625) (lf 126456051843126) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 7453376393276635529224) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302673) (lf 10470121500) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 116558702215196) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 125357211287616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 855785094202769428) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 12886040640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1080980466318344232) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159665344712) (lf 963886875604074580) (lf 123159665344712) (lf 123159665344712)) (node (lf 3244303) (lf 891813893100847152) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 131950455947370) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 101165137043478) (lf 15504007331) (lf 15504007331)) (lf 3440961))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 85769020833820) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8265060181606887161914) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 666609716033650700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 837764098019508268) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 864785690750451752) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 954873079279550536) (lf 1728659) (lf 1728659)) (node (lf 2105593) (lf 8191048005539336503318) (lf 2105593) (lf 2105593))) (node (node (lf 153933305774088) (lf 954875280517398604) (lf 153933305774088) (lf 153933305774088)) (node (lf 35738356211743) (lf 126450951569448) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 14227947604) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 909834889216999492) (lf 3522841) (lf 3522841))) (node (node (lf 2886000675) (lf 1026906483658555416) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 9150611975841031946284) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 56627600613411) (lf 1008908577555300376) (lf 56627600613411) (lf 56627600613411)) (node (lf 98531217821735768159698950) (lf 8855301946572114755638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128805) (lf 7305586267904576503816) (lf 16175128805) (lf 16175128805))) (node (node (lf 352267) (lf 105557411430411) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 100066027552796) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8855464078357723643962) (lf 5436465223) (lf 5436465223)) (node (lf 16175177905) (lf 7453250294686092181516) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 102261695397928) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672278) (lf 8486457149184428113996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 828755800259641370) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164998020038606868) (lf 14227767307) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028272) (lf 7379535393577343860780) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393488019486) (lf 1117015860944126048) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522857) (lf 999907975236288582) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3539301) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1026932871938015256) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 9150539923744552026166) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 891813890416492552) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552966797) (lf 1105944) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 8486403079600620503068) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 8412679173491640680512) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 6493929535256949604372) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 12483354682) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 954875276826345512) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 8855464088253328293964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 101166210482214) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 15033171979) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 105564659515436) (lf 5570617411) (lf 5570617411)) (node (lf 1843421) (lf 136354877866086) (lf 1843421) (lf 1843421)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 15435874328) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12175202411205714526218) (lf 136351656640566) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177957) (lf 999873890375827464) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 109960223064104) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880044) (lf 1008892085552283676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7305766418486741418004) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 954873077803057163) (lf 100615985488019) (lf 100615985488019)) (node (lf 104466155389082) (lf 1080981565829988392) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354475966664) (lf 8412724220483030745172) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178773) (lf 7305766433879904206896) (lf 3178773) (lf 3178773))) (node (node (lf 15101075615) (lf 1138794) (lf 15101075615) (lf 15101075615)) (node (lf 55530505183301) (lf 8412670155297269645356) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603345246266892386) (lf 101166881923120) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 6862963500321660567580) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 8265096210403906191418) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235982) (lf 828744804203675660) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9731940489) (lf 900814492802809900) (lf 9731940489) (lf 9731940489)) (node (lf 1515699) (lf 1035922479140667432) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879364) (lf 8412724213885960978504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 855785094336987158) (lf 1007723) (lf 1007723))) (node (node (lf 10404224882845128286218) (lf 1035940073541779532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115691405495) (lf 868392) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 9150593984532266614870) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 909835988728627270) (lf 3277083) (lf 3277083))) (node (node (lf 1400995) (lf 117653515862040) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 126455380754476) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238163494748198) (lf 7305541231908302716936) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1026926274868150296) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486189767) (lf 7822338321638029361206) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128777) (lf 7231871349203642138632) (lf 16175128777) (lf 16175128777))) (node (node (lf 1400971) (lf 116557292929048) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 131953878499386) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 7305703363693911605260) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 918839882200645672) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134423) (lf 8265105227498765598796) (lf 14430134423) (lf 14430134423)) (node (lf 1157561459784024256) (lf 909828290133966874) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537361557) (lf 1035945571368353878) (lf 10537361557) (lf 10537361557)) (node (lf 141300197744825) (lf 8855274919476792344620) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967038159) (lf 136354475212896) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 1071967769371213898) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 162730942472200) (lf 116555346771992) (lf 162730942472200) (lf 162730942472200)) (node (lf 1477224663142137864) (lf 8412724203990356328502) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 109412288167125515646877738) (lf 1071957875511640072) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980775231620) (lf 918820094950866972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 8412634117704157593628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 8486511185782886891584) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 6494001592850987663380) (lf 991349) (lf 991349))) (node (node (lf 954848892909928580) (lf 900825487919087680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064422427) (lf 1080976068271767592) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101255881) (lf 1080976068272013388) (lf 15101255881) (lf 15101255881)) (node (lf 3326217) (lf 882796791798988838) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 125353654567012) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 9150485875051465343020) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 666607519493423112) (lf 7181475939) (lf 7181475939)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 16643981336) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 864793390150582330) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 125353386082344) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 126454307012636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430150867) (lf 8265060189303468556360) (lf 14430150867) (lf 14430150867)) (node (lf 1117028512710705334) (lf 891794095449096212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963857191810515078) (lf 1026930675532202056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124061) (lf 123152416636968) (lf 4094124061) (lf 4094124061)) (node (lf 14967005339) (lf 123159530176596) (lf 14967005339) (lf 14967005339)) (node (lf 3162391) (lf 891809488611885104) (lf 3162391) (lf 3162391))) (node (node (lf 15101075601) (lf 16107266160) (lf 15101075601) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 8855401020266358947884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 108864000188486) (lf 1876195) (lf 1876195)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 7822194192156302082076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 8855392020763685584954) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 6125012663782550487052) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 94565113888779) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 954863182198259752) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509764628) (lf 1026930673317609544) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007677) (lf 101165136740374) (lf 1007677) (lf 1007677))) (node (node (lf 10671595675) (lf 1117004866834595916) (lf 10671595675) (lf 10671595675)) (node (lf 106115691372703) (lf 6863008545114027376684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 126458199326806) (lf 1810645) (lf 1810645)) (node (lf 3391773) (lf 111063023091786) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 864785690750451736) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 9150666019036560490540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 6124985639985762959368) (lf 16577847527) (lf 16577847527)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 954873077803057176) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 8486421108292781178934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983305) (lf 7305676339897124077576) (lf 16711983305) (lf 16711983305))) (node (node (lf 80999653353768227677749252) (lf 123154631229464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8412580074508629049372) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 109964048269376) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 882806691430170636) (lf 1007699) (lf 1007699))) (node (node (lf 46731190542357) (lf 12214919222) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1035933474257109032) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 9150548943038434689100) (lf 16577650887) (lf 16577650887)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 14362402902) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 7527136367765052981292) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818524) (lf 1117018059967381604) (lf 193520556818524) (lf 193520556818524)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1080981565829988376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646791) (lf 123157516910646) (lf 1646791) (lf 1646791)) (node (lf 7315742797) (lf 7305793433487435923464) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 85771235967004) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 828755799856988180) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 1035933476740448320) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 1008922871206674472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950549) (lf 131955086458956) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 1071957877793341482) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 15301959780) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 8412634126500250615852) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 666609718919331852) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 864776894657396764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8265042167208377647162) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 327691) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 131951865233436) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 9150503904843137646664) (lf 1761491) (lf 1761491)) (node (lf 206716307161204) (lf 999880487445594132) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1035953265466703912) (lf 1564735) (lf 1564735)) (node (lf 122060556353690) (lf 125358553464916) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293463) (lf 104465953325118) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880251736208) (lf 16644137080) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111478853827) (lf 9150593961442522431532) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876165) (lf 122058139721822) (lf 1876165) (lf 1876165)) (lf 3293511))) (node (node (node (lf 79174032212100) (lf 100064618266635) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 117660227125306) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171728) (lf 7305604284502109274124) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812111379) (lf 11543085067) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 1035927976698888232) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803989) (lf 1117002666804592712) (lf 14832803989) (lf 14832803989)) (node (lf 761917) (lf 8191210135125922136086) (lf 761917) (lf 761917))) (node (node (lf 10671579283) (lf 1008922873824018516) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327662) (lf 7822239236948668891180) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305037) (lf 136353804124246) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1071978769453793374) (lf 3162407) (lf 3162407))) (node (node (lf 1417379) (lf 1080958476085461016) (lf 1417379) (lf 1417379)) (node (lf 8412670172895966150788) (lf 7379535399074901999670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7231790284410349322248) (lf 16577781927) (lf 16577781927)) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 125355869618308) (lf 12214255640) (lf 125355869618308) (lf 125355869618308)) (node (lf 98530627489893313900199942) (lf 9150422830154240180278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 8781316786604770230280) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 9060024344) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 7822239228152575868956) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 9150593969139103825978) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248952559) (lf 828755799320117260) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1008908577555300392) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 7896161338824648720460) (lf 52232641372183) (lf 52232641372183)) (node (lf 17181802716) (lf 909809593470238742) (lf 17181802716) (lf 17181802716))) (node (node (lf 15944730714125) (lf 116557561544788) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 999906875724660804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 954875276826345496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 8486457137089800208438) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 792708306576998408) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95118293049477) (lf 9060565016) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 7527172387765978988572) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 954868681233039424) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7453340366678639755276) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 1026922978950807610) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 954873077803057192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 9150593979034708475980) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1080987064931844192) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 864785693569187884) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 1080990361923174502) (lf 15101321437) (lf 15101321437)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1080989262411497496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490495625) (lf 1080963973644107830) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 891787498379329544) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 100064618266664) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 8855401011470265925660) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 126456722931776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 891813891221798932) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 918844280247222283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 1117009263874179112) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354475983060) (lf 8855401042256591503444) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260687) (lf 909828291610361904) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 131950724382826) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 112161729380396) (lf 42336097181763) (lf 42336097181763)) (node (lf 1035953273856082082) (lf 765696606900404250) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473729))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 1116978477548240924) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132727140365) (lf 8412634134196832010298) (lf 51132727140365) (lf 51132727140365)) (node (lf 13503521126143666798638) (lf 8191020978444014092300) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473609) (lf 864785695783780396) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 828753600967917590) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 963882479503720524) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 15435874344) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 9150666041026793046100) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 107764488208452) (lf 3162395) (lf 3162395))) (node (node (lf 3422871587) (lf 10469212184) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 125355869110316) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 6493884492663606050824) (lf 65427854647335) (lf 65427854647335)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 1035930175722176536) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 105565330604086) (lf 113812943986883) (lf 113812943986883)) (node (lf 16711999717) (lf 675614716265152520) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 109960223064088) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 7084387479601361141788) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 125356808634426) (lf 6376005711) (lf 6376005711)) (node (lf 17248952497) (lf 765688907835981836) (lf 17248952497) (lf 17248952497))) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1080966172666970152) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 954875278302806092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952545) (lf 765696604417376282) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164998020038606860) (lf 14228217940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223011888) (lf 8412553061706957799468) (lf 175926223011888) (lf 175926223011888)) (node (lf 1576312102153994270) (lf 15033253984) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162411) (lf 1071965570347958342) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 162730942472230) (lf 1080976068271767576) (lf 162730942472230) (lf 162730942472230)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 909828288926007304) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 196619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8855337961075482624028) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 8486466149786613104704) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 12482723851) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 1008918473160097832) (lf 16711688377) (lf 16711688377)) (node (lf 15101255893) (lf 9150611993433217990732) (lf 15101255893) (lf 15101255893)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1035953267681312868) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 8412616112101741101100) (lf 6644359235) (lf 6644359235)) (node (lf 2105569) (lf 16107044970) (lf 2105569) (lf 2105569)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 131948912394264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 7379562422871689527354) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 1071931485487497224) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 116557292929064) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 123155772080156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 954873081494143048) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816283967642) (lf 14362001448) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967087307) (lf 8486511196778003169364) (lf 14967087307) (lf 14967087307)) (node (lf 3195157) (lf 8781505959779352690736) (lf 3195157) (lf 3195157))) (node (node (lf 12953297041) (lf 1117024658043895920) (lf 12953297041) (lf 12953297041)) (node (lf 55531042054213) (lf 954857686116761644) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603345245797105732) (lf 855780694075883568) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686285) (lf 7084324429206577840156) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114897932) (lf 8412670162993851039802) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436235950) (lf 7231799293808627335180) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187981) (lf 954857688062918700) (lf 1187981) (lf 1187981)) (node (lf 1466517) (lf 1080958476085461032) (lf 1466517) (lf 1466517)) (node (lf 12544308438262509879316) (lf 9150593976835685220424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007675) (lf 882806692101259286) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 112157300195339) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405487) (lf 1117024657037197352) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820701) (lf 1026938369899003990) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 108863999836230) (lf 3293467) (lf 3293467))) (node (node (lf 1466531) (lf 131948911853592) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1080958476085968940) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 7453115184498247565320) (lf 16040911075) (lf 16040911075)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1080969471201902616) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 7896125297933001785398) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999689) (lf 7305658325498614562824) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 116557561364504) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 102265050841116) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 136351925076026) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 954868679756480552) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038151) (lf 8412679180088710447180) (lf 14967038151) (lf 14967038151)) (node (lf 3162371) (lf 101165405175834) (lf 3162371) (lf 3162371))) (node (node (lf 10537361549) (lf 117657073172566) (lf 10537361549) (lf 10537361549)) (node (lf 12953575601) (lf 9150422824656682041388) (lf 12953575601) (lf 12953575601)) (node (lf 14967038111) (lf 1035953265735155812) (lf 14967038111) (lf 14967038111)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1080980466318344216) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1008906379203444790) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 7231979435594699227144) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 963856091224653852) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 8486421093999130017820) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 958565) (lf 828753600833699860) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 963875882433953856) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1117004865827602472) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950551) (lf 1117004865827848268) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 891803991053746214) (lf 3178765) (lf 3178765))) (node (node (lf 1302679) (lf 1080989263955099748) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 109962706092076) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 666607519896076296) (lf 7181492323) (lf 7181492323)) (lf 3211583))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 774704900767809564) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 8855301948771138011194) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1080949679992946716) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 8412634141893413404744) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 1035937874518523976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 1080987063388209192) (lf 4362575917) (lf 4362575917)) (node (lf 14966939803) (lf 1026937270387376212) (lf 14966939803) (lf 14966939803)) (node (lf 3211543) (lf 882809992917844030) (lf 3211543) (lf 3211543))) (node (node (lf 105563720745104) (lf 16643981319) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926681079912863791333380) (lf 9150548925446248644652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 12348989520) (lf 15369789637) (lf 15369789637)) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9150539925943575281722) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1450129) (lf 94567328989228) (lf 1450129) (lf 1450129)) (node (lf 34638307680295) (lf 963870381587218472) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 125357748158536) (lf 14295916741) (lf 14295916741)) (node (lf 958557) (lf 999900282413105174) (lf 958557) (lf 958557))) (node (node (lf 102814874558611) (lf 13691314252) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 7084369473998944649260) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810637) (lf 1080981565830152278) (lf 1810637) (lf 1810637)) (node (lf 3440925) (lf 1071967774337515594) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 918828887084204056) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 131952938975276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 6493920521460625080328) (lf 16040911047) (lf 16040911047)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008916274136809496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 9150503894947532996662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081609) (lf 8781415865796572561416) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000833945388945089052676) (lf 125353386082328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 864776897476165660) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8412634137495366893632) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 12214255627) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 1080969471201902632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 8412724216084984234060) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 891797393983979546) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 14362001419) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 7822284272944942678060) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348688) (lf 15301689444) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 14362001432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 1026920777712959542) (lf 13490512009) (lf 13490512009)) (node (lf 7315742765) (lf 7453367386077380771848) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 8486457122796149047324) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 1026926275271098432) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 828759098391920660) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 1080969471201902603) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178115550791936065562) (lf 1026937269984591912) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711852233) (lf 136353133035596) (lf 16711852233) (lf 16711852233)) (node (lf 3326221) (lf 891806190077001770) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1080990363466727526) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8486421102795223040044) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 792714906532446228) (lf 15369789635) (lf 15369789635)) (lf 3350935))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 11068532865973856059404) (lf 918820090991149084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388921925) (lf 8412616119798322495546) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 7231790286609372577804) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 1138728) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 136349911810076) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 112163608428616) (lf 14430134467) (lf 14430134467)) (node (lf 25233924212) (lf 1071938082557263892) (lf 25233924212) (lf 25233924212))) (node (node (lf 153933305790484) (lf 13422878792) (lf 153933305790484) (lf 153933305790484)) (node (lf 35738356244535) (lf 125351439925288) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060556288154) (lf 1035944469642133588) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326231) (lf 999903583229689918) (lf 3326231) (lf 3326231))) (node (node (lf 123158188507280) (lf 819740897712504856) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289283) (lf 123156845821996) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 130854232744046) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 900799099506311300) (lf 109960223064075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 94568469331996) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 8412724206189379584058) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171696) (lf 7453178237092054122508) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 1080963973643681832) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 13422641224) (lf 14295802005) (lf 14295802005)) (node (lf 14020074998952721350716) (lf 7305793441184017317910) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12550660251) (lf 1008922874092453972) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 8412535047308448284716) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101304989) (lf 1026943867457142880) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7305793463174249873470) (lf 3211559) (lf 3211559))) (node (node (lf 1876131) (lf 11543085080) (lf 1876131) (lf 1876131)) (node (lf 8412670172896167501956) (lf 7822257256844736544822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p33480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f60db80dca1f707ac10350f9853219da3a3c0630092020205fc747017d43de022806300f940a606280d1205103d602480f4a1eb110404050f3a0ba0282042c04b0109429e14990a68ea721043a950f18cf6131a877c5f9044943b61c381dea1d7023483d50e98faa1caa38fc05b011e1c7c8624fe980b63fa2873c3ab217943961cd81dea0c7418c05f50e3850240d27dac5711f6943863eb87e790ce1f9a86fc095051a03723a0c05b017e1d04432872b00f2001485a42c7858e037286ec0f703b1436e116867b16e1419605f9065028d4366033828f01b9435e21784c4a1a306ac04590d0a1ab03dc06e50d385f61d72868c0ff05f641ea867c0c905a543362e48206a19700e405050c98cba2b527f4c22d05763fa481a50c58916016c1d590c4a18f016c862c42d08111d163a280bea1871fcc26350c181de03723a2c7450e5e01e23a5c74b017d42fe27f854ca17b18bc22950bb8e5e1fda85cc2ad055e2c8a85bc741017d42d681d821aa0d704c42805049866e0da2508c35f14211e1606c80d70bf219da3aec05b0eba20543c2821900220014824475d80b61ccc3ae906aa0c7418c10e47bb90821eea859c2510595413e00b80bf209e1c6a858c10505e51e5e40a8796a0ab025482a50af80ca071428d81548fa721543e950ad8d123f02855c33706d51f7e3df87dea1530e44853c68905a5417682e80be8e871d0c05f5051866e02fc8288168a14b1d3c09050a38f8a0e3a850c05b01c2027403b909f8e5e1cea84ec0ff028908ee19b823a8f5b019c3d6509b837e42661488380a12f023411d5095845e1e2c42f509386ae0aac1c747b190da1ec2848c8410f29423e14d83808107018c0238082a11b0cac191508b8ff61efc39f5071812203c413790708f8b1ffc3e2471d8e3a1fea844c28f04451b6e36d885b8dfe2164436886a8f17213c3c547258e4a20123d6c28f0f591ffe42e885a8e931d2405f47af90da1ffa394c3890e521eba843c1bf070940b6077902c8e9f1d3c433872c8efb03b43be503d80ca070c81e508581e6075a3c7c8650f1d420e0248fcca10307942f2821ea0ff21543c0472f90aa1cba839c05f045a41ca83ec67b0ccd01f6076807ca0f7017405f9065029541e643b87aea0ef03641c25075808e01fa839c03b00e91ce64338738a06340c415b4fb58d4a1bfc7da8850a0831a948208822a0e3013c057479190ce1e42831d0630f0141763a088650e6d1df60488045015d1c7e3ef871d817e1c7c3a547198efa1e1438c871d0e561f7482e506f8e8a02fa82ed05d00f141b605f84090e8a1f6642a87d8a0d701d40018144a0bf417c05f5069808e01f2833c29b00ce0c243d65061a0c202fa3acc8550eb141963ac906390aa1d12830c7471fc6051282fc74905721e9e38e87a6a0bb001c204502d8122067c816475590ca1d52817c075017e40bc395505b90821db2823d0470ef941660d48144a0af21943be476990ce1da282ac1ed049d1f5643287d4a0a702fc828c769209f219c3a1504d872e0e02825c0c505951e0e08281528eb71d6c4208782a093051403a8755208f2194395504583720e02821c8670e9d410643b8850a073025481c503f8e3a1e1241bc86d106d40f61858152a0771e1405f871d0e9140e614b824aa06f00740188206a06b079410c5033856a40c605f87a3205f21943a0502d809a02ba815c1b9070940a6024807ca04f031c1c2484d80ce0a6c3d6c1eb04451c8e033829b03d608921bfc72310990df61bf80d706f91c9e06c838083ef1c9c3d641f583ea07dc35947258e4a2182812c56b0b39408e35e86d8a017402c3d7502185b60bca80fc1c7202e0e0280ac6ff0b3e405443547c19fae00da394c7290f8140762ce86b9099e206c40084eea0370e2c18190198f821ea643b87a8a02f036c2cc501590da2062809c5770e0d40460a08302a01f1ddc400c85d10011d8e3928762a01b014c103500b90ee215a804c7fd101321dc404500785920b0406e50058d061c1a801c0310066171a800c1fb053209227ffc6c71ffb05042864ffb852e091a390c6ff10de1c8441385cc9ff30a541244ff790b6217440d4ff58d72133c2764ff3803a00cc1fb4ff183de07b41a74fef86960d3c04a81ed052e0922291c5290a46045a07ac06301ea01f2041c44901053fb6381857d03b607640dc83a29fd71c2c387862a9fd31df443287a29fcf032406c81d89fcb01a420f86cf083901fe03180f300fd3f8e420875a9fc3107c7efc5f10bf61aca7eec0cf01aa00da7edc6b70ba23f6637f882710ba21ba7ebc1ef03e21aca7eac069093e10727e9c6eb0a993f4625480dc9f9f122c2644fcd81e63f2e031807c9f9303cc223480d90ca20327e3c105026907862be848683b7078406281da9f8b195c3834fc380c603d4040444780c6111c0404fc181ee0e6c16945a78376075c0ec87130b4e1c1a7dfc4df09c23eea7dec6ff071221ac43687c29f7708140ff80369f73195c7dbc5850e0d3ed643b88689f6707cc1234fb18d6a1b6c2e68faf90b2209643688249f5b09647d5c6ff0f3e213c4384fa98cae3e9e2be87068dbb1ad435f86dc9f4b1ad47d1c6c10db93e861ac835b17513e7e550835714f53e7626c84db006d3e6e37782d906be0d4419d4f99855e191412c4f97842608ba36cc6b50db1349e25b84bd1a4d) (ReplayFast.packedGroup 6 0xd640c751bf8b6a18d28dec7130e0d421e14b8345210d46ee02f87dd0fb240fc837800d0435430604890c0a37315dc2b04f1b876210dc20e4efd90661a92772c05101613b8e77181a91df93b8e7728ee303623c6a772c1af035606cc7724efd835a06ac77e51b78e721f5a74cc0e901c2039c74c50e9881243a403c51b58eaa1cda8d9c0e308c601047f051b1808a02c22cac59509ba156a8d7c657090946b606480c70ce546ae08982dd030546a60de8152a34f06bc17d8144a34b13742b985910ab5468e08381b5032a060a8d0c20705be0bca8cfc0e5008211940504f93836e0e5c0ef4f8b838e16627c4cf8b091e12647c44f8b9f2612347c5519d8c021814359519b8b8e1aca8ccc68505a1465e04881a4a32b160c3835193860e0c4c8c8c3bd07761aca8c7c7df080d4146046828320a1411e823821a9eb709bc8164ef39de63d6a8c6c3a10e0d0e761ce8706a3070a4407b9182a317411c10c518986660e128c3c491091a3ddc7b685f7230b10e420f5183872e0b2a8c0c065038603728bfc039085e119403b909fa13e027a8bec68f0e0d45ee34786e50c55406680c8388a2f3070c148839106160dea8bbc2930d120b3a87ec06521f945d63c98759213945ce06b81d6a2e30a14837516f8c9e1c1a8b6c5810e0d45ae19b81ab02d145a61c0838322cf0b8c1a7516586e203728b1c64f1f6d3f460e38fd0a2c30e9c203515f8a0605528aec05707ed456e0aa80330839456685e83faa2af15b437f5135895244d28aac31b062e1aca7e8c29f1fa1454e8218122a2a317543595139a27204828a7c6790c494536232809ea2971bac1985149818e03141c0427384e61c1a8a3d07910d145161d883f6a28700d41fc513d903e1d2c39587df227945062ea8206a27f3f5c103513d80f244ee0038406a2731d543a651378a0e052a861c81f218544d614f8674a267146c0ac513187621092897c2dd069d44b62928f98a2571cbc03c5129894e0ec420f5127a1ce054a892c0491f95448e13980b2a2430e9c204511f8f961bfa88ec641107943d61d8843907f543ce7ec85caa1cf043c17950d78bba0fea868c73b0ea20482865c3b107f5431e37f87cb071542f61db83b50d6542de027827308f602ca85ac1ad103d428614f8382a103011c7e5506988821d1a831cfe902a93fb621e84229fd31b4c19043278a3e107218fc31f0d560c9a7f0c08921e53e8602f90b49f3f017c8314f9980d23f8238fc4930e3d21de13d8fe88e33018438c423b811a08ea43ac0e921ad21ce04790bc90e3023c873486d850e4342435c0612101219e04490a090cb16147f6485d80d243d242ac48d218d213e04490ca80f3016c03c407580b601d203bc05b00ed01ee02d807a8c6b1bb431a46338dda18ca318c6ed0c61173e35b85ce82d3022c0b4421980be0862050c089014108f6046823c82d7022c0b5416f811605ba204c06108110276044809c889f023c227440780c2101a206c0610819102e030840a82db022c0b6421f80be087a10dc05f0435087602f821c829701740a5414780ba051a0a4c05d0291051602e8144889b023c2264451811e114204fc089013d13c635c84f089eb1ae427a44f38d7213ca277c6b909dd08fe046823e88a7023c229433b8dde0cea19fc6ef067d0cf6377833c8dbf1ad436f44ed8d7213b2422cfa11f3d210e1ab8f988ba31adc2e845cb8d6e172a2e6c6b70b99210603290688ec321743b0482790ba209a41ec86d10d51e76436879c8eeb21b43ba475190aa1d4240fc865216d1c5e43287168fcb219441e47cd90ca1f923e5c7cd0f951e863e687a08f1b1f343c6477b8f9a1dea3b2c7cd0ec9207640f881c900b207c40247f1903e1fc23f1c81f0fc51de640f87789077213c41d4833909e20ca3f7c84f0fdd20a642788288e3721dc38d483590ee20d2417c877105d1efe3df8844902f1efc40b47fb8f7e1fea40ac8151085204e4208812802f219c00b47d190ce1f4237fc8750dfd21be43986fe90d721ac37f486990d21bfa429c8710dfd214643786fe8d4b214c352471b90a21a9200bc71b002d1c5e38b8016a2370cdc0d5828306d1438e02f90e2a0b303fc02e9058a113019c8445001812a40027fcc0951ff13fee04a8ffa888f015c22340b5812202d2059c0910165088e033822288b7025c22d422b80ce08aa113c067044d089603382248453019c114424f812a093a123c095048d092604a8248849702541254fb3812a3eca126c0950499107e034841e82a701940a9415980ca05620adc06502b502c604880b0815f0244057415780ca055a0aac06502a9020603180808307024c0c1442180d21082211c06908451076034841c9fab0ee47ea4fc380923f0a7e4c04b1f9144663298706a22f06dc3c1c0650f051e7e427879ea0e7039c8395115873e1c1c3298206a2271c4c7d3511180ca06dc0a9407d808a019403e510f8e263ea2886c65708f942760d5805f05f64272885c5dd07f11db6045876c86d71ef41b551098b5a441e2d78706a20b06ec2d581d8a12316ac0ed442580d210923b6c16f0eda08fa824c599206b13742b0476da1221db23dec8150f791e06143805f035641243c090348f731c0c1d147818f0221543dc51039e8e08b47174ef39e560bec77947eb8f7e1faa880c7370ecf21943b350ff80660ff2877c06721dd)) (q (ReplayFast.packedGroup 6 0xd5c15582609127237c46292b71126245c450891324c2231495a92b7112622844898641122e246438688251092216c06680cb070a0e8c151867e9143080c4624893918a080c95a88c51252224c44ec5390c49224e94e885b11262294066893101960254049899502823ba47708337070a3bb2449c8c50406224a44bce131e4e10ac794489390b6231495a92b7019a00b4111929d1252033c06686710426025c04a86250a72110c2a0853f089225ac32b88a111263bcc7908ee71e6218bc4b248939126227444b84b907a23cd24b5c213012e024404a827509020a8c4509261257220b2450c097012222844b589911d7a3bca95cc78d045d4ade49489d4a56b231449482030c454ace7908f2b0c5e3cc2881c65d1e61212e413884a9233197448c4ef39e563bcc1cb9102a08f411c03c52a99dd63c8c17d8f40918b23144984ebd8282371a739c56f023a4872737c3cf00e638aa6e3cdc71ce6117c7374dc788c2118c781498f805a088a4bfc0970122194c24149218d620bca483d2390b392316490901111fe216c48388c5139a263c11c863f05b20d4c048802b003602542b78dc71d0e061c09a8ebc920f15e44834971900a13b2483c1d312d12406326870691cb161424148bd8af222e604b80930abd22ce23284f490b70cbc4ee885b11ca23fc1cd8091012a09d431b87050cae195437786b5255222e434b86c1120e244c45985cd06aa15c47ec48b98dde1b6442c8825117a271c4b58901117122f637788bd12e224061aa897e91cb0cbc4ee89010d822394493c8590db1239642d88e5012202544128927073609d2494c091012a0b1495349278c6e195449489c7124d4ac6382827490b7216c49852af8122024c2c1813103493e8e33488150e91216e7d1832f13ba216c06580c123b715cc0ec4fa3873e1c1c00d802d04a2265e2ed820692ff15c436d4969819e032c04b8093206a16642af49658282265a485c0970122120a36dc6b50db5216e0e9885b12ca1614954485b8af225a432583530dde024404981a5023204c442d86b510de214440291da90b71ad4485885b1f4525a604880930aca15b42b481a5026225fa4b2c3530dde1ad40488093120e25a47d187ff255e21442b28567034a04c44b252af8c7e25c2808c097012615d495550098d8e4042286c56f0d8e050408e850d201213ba956c02b003604d2955c4d70ac14aa6048809305e206928a3c5ef0d65371e377809501260cfc6e39146a54f194413a52a58c7e08e419f8633254720ec3da52a1907618ca47bc275019a23da4e3c5b50b9923de06082d283f71bbc1a981fa86070c0c4e3864511ed0c0e31c863f11f107de36083030db207dc431529f83ca1c5a81ac097012640d280dc3510d820b641af901aa53b00ac0658152a537033406082cea5330dfc42951e3a3c6214294bd20309d94a5635a86d910b24a4e412883d0d361732948c8630db14a3e14a81f304494a3607b928b03d60a3c103860d059d4a2e1479282964f01440594869967e2cb41e68b2683f718fc11c886920f20cea0fcc1f903f61aca944c6b303f60d3a943c8190b394a1604682790e914a0e0f58224a50316ac2cc51858762461293fc49707561794206527d8bca102a93dc45b24f315dc9095277811e125440f527581e209940595273837e0d140c1527181ee49be0dc80dca4db15f42388706a4d703dc934c1bb01b9499e2538422a4cb0a3493250cd8f9e1cdc232919f07ae0944866526584c6092a91fc1b9247d3d361cd83931e99498e01992311f3a04d2930c641243d497e2e8925d9f5e1b6292dc3570715479e26e91e6a4b316d42e5525780ae456292ac3d10796254a929c46108be397a928c6b51f4a0d5c42d524f86ae0abc7de524da38e18ca925c67f24930dfc42f520f86fa0b74907837d0372075c0bd834e8e9f04843a78076a48f03bc73252458072118404f47998f7e1e62921c73d013d49060d480ff02d148fe148837aa47b0a44165523b892e18bc0728461013e1cdc3e68450a4732074437523781d2122c8325235812a0a5c06e506580ba4192919c057006d48c62e1922f8da21aca916c2c30cae029413a522b8a3e06f4086815aa4531294211520b893e482a913c1bf068a0a5c1bd5225868a3fea16ac52f0a6a0fda166c2d5018e0b32911c1a10e0d48861b682e30691407637e901ca43f16cc2e6521d899e13ba90dc82f104548663868706a42f15ec38352158af646f2909c4dd0ab948460838182a41f06e4906c2970705482e1dc841ea413209c41c43ff8e121c1a1fac3f500420ffa903c85306fe1a02902c05108e60ecc1fb5203900a21ba900c70b0e0d46fe31d91bea3ff05ec89751fd8f5e20942e5869f09d947ee26b8500a3f315dc05691f782f606928fac3ef0a0147ce369852ca3e31b4c19151ef90a620ec31a51e5a3ca13ba8f6c70f0e0d47ae2bc91e6a3d31de443751e782f615728f2c80510c21b628f1c80109dd478614b8380a3bf1c4438351dd9032206c3d791db8ffe13bc34c86d888d712e4321846a825f04bc28051d98b8216fc01b51c38ad6470a8ebc4ed078a121a8eac4d70ab50b1e15f82c6a3a71f141c551d183a2072c06e51cf855e09728e6c5650e0d472e16e8348a39307b412451c5811e02248e251bf811e02348df51c78ffe20e28e2c4b908d5470e04580892383) (q (ReplayFast.packedGroup 6 0x13dc46b49039122231c06880c303be0e7c0ec842f097a109c108806902763b5c288854d11af235c2c188d98bb21c1a46bc21101a2030c014801903b2077c2c1839f0a02235638383f9098718dc32784c3139e26dc2da8ef30dbd233e43d881e919b13542c091f4918f01a4448806300ce385c0328e0d095e12fc213821101a2030c2a5850303b2077c1c98e39035e0bec143886d1c22065c0ca8ded1bfe022407d907a9177195c0568486912312f444889d091530e4c0ef48a3873e1c1a448c891113f1c4497e4891885210b425784b5084e084444888a3113d229e2c1906a9147018c720821109ae15d42a5850311461584383888781aa00a444348a380c6019c70a85571c7e0eac22687e90fb249fc8028e42913f109c2a6489587561132448c0290032109c44883f71116404a448c4271116223e2ba8706911700a400c864f0bb20fe2443c64f08b521e643c906490ff4c1c71643d387a6243a108c0d104224be2405c2131dcd1ff62b3859c8ce3005400290e88987193c4e24211865e046c3869243042214fc44d888f096a130c8b688908a1b19242e8450b885e3bfa108c2110236490c06a80d300ce142c30f86171152228c28688a70ce2440a286c11b260a221a285c06900520064447842d085e4c2430c83fb1ec50846108853901aa034403192548423046c447811b2486018c0148019112a4c2430c83fb0422227a261c89b261212d4327889082374c1408d44b3885e0574777413b80d204ec1e4c42d085e3b3a09dc06900c604e66ff84291bf9046e08d853f0dd61c34974411b8dd6490c031802900324b84972811b02760fec09c895112fa08444d041398276151428180290032490c97283fb0dd604e44668063119e084446a4139a5ca0f242f086130272240c1e9c4bd123504e6014801907f601a4032806300b2082c7048e2b1c5a04e424683a70852102c43f894b12a61f5c1e98016879300a400c83fb00d2018c48889af0792084c7158e2d0852255a1e4c063120608461e78e2a8277490c97286eb0a72187c30b844325ea244446c888b098612cc28589af0a1a21f448a8211041a019403180591c1238ac09f813b07a60f24827450d80ca018c0a08e088a17019403192e71c11046e92192e125ca1bac386805901d2256c2a284270c3e185c97a8911099e236444585670ffa12e401e850b10f6231c46a88d700f23ffc1e482150e56202c38b87af02364872285c8d9099e26bc11686410a1a245436192611046209440488490a16179433f450d899e034c0618065028214341098eeb117625b416782711f6d23664df88d892234c0c46747fd899e159c27688030ffa20a44048fff122a4984488495ba4864b8497286eb00520064281853907f64c344a8894b12a6240c43f80e901a6030c034806500b2006401388cd0426083c105806b045a255c309895b0966190494383c926263bc4775840b059e1f5413790cd1cd94c4e09e8139209d4a1e2b391fd250d4c360349307885a10bc7b152e5a5ca4c1c46952e18dd6490c98685030a724c4c98b80670e1a00a400c8f2707f60fdc30c92e0a62f03a406880c300d2019c032842f007a3b9c794815d091a0e9c75b840703b2067c3eb81851d021ce48a653158e561f54203531380ce018c70951b7a36e027a988c029003217641fd530d8dd6019c031930d1c254c3e3208906a61b151422180670dd6490c0328ee701d20344061806725ce0574793806b1d6e07640ca819f030a3c2c740914d01fe06a4880d10102d54c2e32a8706a613226c25e88a8a60f187430c88cd097a2362982c6cd065a4b7a97fc2b3071d4b96307861925ca4bfc25e89bf9236084c4df52e58c1e187497249af9222084c4d753039306084c48452ff921e084c4d152f18fa20f52445c90f1346084c4694887910e4bc444552fd81a24be606181dea5eb264c486821311a149562cc8e32a48722b497c924325e9052e10f875b0295490e06a80d10b3214cc061806900ca00a400c81df03b206142bc832f25fa3b240cf819520924bfc1fd93011ede3bd47508f171ece00e407080ff035210ac0b5894b20b64954921530180c638c297fc70d01aa00a430c92e108b54bf603280631c624bee0ae8ef4a5f3035406885390b324bd297bc32f03bd4bd63758f78a5e73dc42f28f7ca5e3084c45152ef84c60b2a976c5790e0d4bae1718328a5d303440618029003207642c181310e0e0bcc2ed86b12342140432b83f8a5cf221c4688141118d4b96481821312ad4b8606980c30ca64b84971c203059d4b864328706a5bf019c03282db06494b7603480631c5a4b6e1168f44a5b31cc43ed842d080e001c03b52d784f63e8238cc71904354b56171834aa5a706f428f8154a58b03940d68187229a440496252d18512086a95bc4c5225744ac3fb4045808a4ada967c7d30fd14b36253841ea59717fc94152c981b203240ef52c78192031c33b52c581fa061c0b552c383ea088a960c05d03621d2295fc4df257b0f0435952bb8502087a95cc1af02954ade0768080a56b474c36f50ff80ce089401680dc9de7216441285ca9d7b13544cac6d30d6526461e7925892d706e491a49658c82159c1e791fc89d31a7c27485ca92330d6c48c49318fe220aa48cc64b0136214c3f7846e922f19742db86309227195c0568274914b007487f48a18c92) (ReplayFast.packedGroup 6 0x39241cd83930362389471c8e4704f603ac17d848f10da41ec708887d1102220c0c149b7805200642bd8db692e7018c0348e4712e601947068e2d084e22b40a0813f0b5a16bc2d58e490dd61c1c4db848f00ce01a40318e1701a6030c6ff8dc304f60a1c1448e251e9a46647254dc39c0a019c03480631c2e034c02c802720de41fc6e18e009c0b034c0348063004e0234700c2491c3937fe06980c300d2018c00c80e501d637b471280b30c9e0e6c1684dc383ca0a04213821f0bc218a432686269b83010c962497380c601a47168503084e034406192f70a95256e6f884291bd5240e71184291c4d23563468fc08277022413d80e30e95040e034806311a90406081810100d2018c09d88d59c5a38ac2148e30913f01940318e0b0e3b10a4707413b8202040c17880630276380a260ce1705ff38542148e1883d347b444f410385fe10bc08181e905e225ca0f4c2ff085e07a217fc103020201a47b182f11d9d0be642f86de83d304040348956820710b421581011da210b4215810105e23d9a080c42700520064885895b05e207a40318e0312b61bac17c82ff03d2130446a8507036215f424c842700ce040c38e8e6508e63aec6e18dc11d863b6c04783ab02011c76213849908ba15f446a81b10dd6040c38e8ec28207040c48148d580ca3ac2260c1e905fe0be403284c10a0e3ac2260c1e905f20bfc24c895b00ce019426086eb1d623aec6e18dc103622354732847908e611ec76d83ab12063b0c047810184f608b40738059000641bc03687d902021034008821520f5240e1ce917d139d235621386eb08ba00e4070871d1d86040c46a839d00ce3aec06980c300b2273c165868904a23b7c1448fe091ab13ec7e9471d81c200e40338ebb00b20064013827b1fc20944261c5dd040d13060318e0283d30be417f849912b6109c0328063085a37cc28384c307de07a42cd8fd283d3018c6ff83ef03d201946f981b108ba109c02c84c10e3a03946f084791fa616bc481471d8e3a1322260c4c111a937fe044808f1bc211cc70048d580c607a40328df3036201646fb874a89870bfc216895b00c61bac17c80651be6141c213802900320fec2618dff09f61bac46a888b113e14bc44c899b02ca1d9443186de91ab269c2978998898700a400c842707f613ec4ad86eb078a0344061859b097a130c45181de85ff256c21383c505f203440618069005200647028ed50dd60bfc2cd84bd096a077c7e9839f09f6240c46a4dff8cf218aa17fc06900c637fc70386eb00ca3abc0d8848f01d2109c2c380591c7e1d2c40b858b0a0615242a5857b09ee16bc2ad926d05fd38fe061806900320224047808b1cc23b4c759819708e602c2703c06700d23ae413d828705123b047668ed907221a244e74e0585e2256a6fec2391f35256e034806312b613fc6fc8ec7085a3b226fdc75f1bef205c2c640758d621aac296400381ce08b413d881f20ca1cac00180749beb07947d04db78afa0fda6dac6510e0d235e83f821a91a709547f042f991ae0be403188d305e238ca4e7c0d301860b4a469c5ab11a527162ed862a936f19544d1c6510c552686329864f0c55235e469806911ae10bc21585ab1f19256e213895091af234c17c88d70b52109c0348029003226844ad93071ecd268617882f892b713fc1fd83f70ca6268246bc06911ae0bc47b848d7884e10b47c384ff12a1234e4ad89aa91071b4c97542f991a60be403480631bfe256c44148d385f201a42d58ed685ff04ec21380290032442a17cc2f912b60bfc44148a9845a234a441c89b00e6234a17fc2f9085a16ac76e42f991ae0be429b821085f3235c0318e0512b6140c03184270a22146417c852f0b4a16a44db42f980c637e421389a91c0604ec24682ff11520be42f085dd0c4d0be644182f9134522a606880c300c603ac8728df685ff01940318df301a2030c0d788a91bf50be60318df903d236dc0338df500ca37cc6da805905f20bfc70382d7228d235e0318e05084e16ac46b41e980c6019c6fa80d301860a24143827b1c0e37ec8548df683cf07a40f3871a85ff41bc3ec840d00260ebc1d6907b05fe271217cc5e5051241bc3ec840d00260ebc1d6907b05fe0be44e2c6d90e36215a4dbce0302764c44383495b80c6166c463895b136e380a4dfc7db0fb23f8c837800b028d26de2cd82f1118e256c98049af8b6a18ec2e648ab8dbe22aa4d0c02500323edc09a410381a6030c346862b0caa0b3a080c27b00b21d0c3a492d7002e40fc2f385e30202040c10c871b2626215c36c88aa92fb16cc2e5496d850e434a4adc96d05e2256a4b9c0691da925b646380691daa231c213821100520064013842b1da225b427d85dd07f2081c3158657113f227c383496d884e10ac4a88ed092b7231c76488c7084e0844034854d09fe255e7b7895388563d9a4a8c0290032435a463c427042201a40318891118e38b49838951217e3b1a4a8c89100c601a44638e2d00ca3bc44a5c15d115924462ee826f040d231e463842711af08442a548c7918e10bc44884af096a12fc25e84270a06235c10880d1018601a40338065005200640ec81df032a06841cf839312061c1c26183f91dfe3ccc7bf886d1e39240e38386530c9a25ca46bc8ad118e10bc44884bd084e084406880c300d201940ec81df073e240c0ae8eff0a9a)))) (q (q (ReplayFast.packedGroup 6 0x37dc6cd86471a6937de31c863d0c7634b26e1cbcf0c8a358a4dbc6c30d7e36b24d4c6d30da210824d0ccf90cba33fa4b9c34f04c63fba4adc3d1079e2c92076c0ed2361255e13189518bba24e60f68206926f135c2ae491181ca12447f0490f8b8a00da481c7110d2123661d4845f089923562fb92cc919f07cc7fc48c7821a40f2455c2cb0ca20b4a454c0f703ae077c16582d3113f15fc337c70f1b6919b633680db0cdd226e14782248bb3014405745a183b246f40eb44798e8e01fc0648021083907a632385ca828b1af42d98ef30db104ee3238fb08207179496841018202040c0a2842703d2019444f842b085a3c0a080c1450bb204ec215842d020216ac7c381b10b4104060818145027610b4375810102ba00ec21388ab10c2207423c48818b0214022d0c59b020204ec0ae814501f612642838dfb095d04ee03181450bb2040408185a10b5604ec72082ff8852393209dc1010206176444085a10b5a16bc3838145093206c408085d905fe040c2d081191136140c2cd80d300c6016446a89031152256c6fb813a9153030c00c9122910316842d686eb1101226e37584270a9215ec8fd488b832e02c2440c4271342441a2d0c6eb084e152c08c842701a2030c375854d09aa14042c181d888f303ec44d854d0b42139c2d18479095d206640c85a28bb3109c08185d901a2030c014801925fa0764440888b07ee0fe427d88d891170064013858511221c1a2ecc427020626dc2d786eb0e0e222c2ec862a9123195c88a48838dd618aa440c39f25f921f691c85a290f3425c3cb92848f8b0bd4913450b87220e0a17fc06700c60bfa23cc56b22a61d5a108c6531f6d0496354811b8d620ca2081c101024a018c0a280650206382421692fa820704040928145084e0344061806302ba040c10885030a0e38cc2d581df0236152a1e9c53d0c5508460318125020205747188063024a04040ae82111bd2022423c80671c26051421380d1018601640148019091a03942ee895107f211741e992fd03ae16ac297853d030a38cc49b899b013e06c436f873710c6207c3e5827b050e0e321e9c019084e00a42ee83f912a213ec01383d30cae081a1e9d10723be019c03181250202057470980650e0e0e641e9421180ce018c092810102ba384c21380d101860194108447980ce018c092810102ba384c21380d10186019401f80431bd238ac108c211216e1c1c71885af03be0e6438883d3863e38a417d83d2824b0514080806500c6006401381251c1203ec7188429091a38ac23c81b10a0e1f14710850b007e24446f4450b80c60494213810100ca38247188145085238ac23c85070a161d5c821895100c6019470480fb01a2030c2738123030a076429788988f8b018c0328e0900ce384c13d80eb10f111e60928063028a11e4718450b824a018c0a28e310202019470480fb095e11e671985ab112226aa108c029003211e44404125828a10b4080842700d2019c00c8027024a255c79690731e9225442ee84fb040e09c48bd8706824b08440808145085a019477a80fb0e5a410c01d8427024912be0d88507028d08460a2842d12a5051603484af0a1605149838f6e828b040403280690a163bc407d84af02ba00ec21381450e9a04920a2c50b095e040403280691de2057407d84271ede03a40a285ab1ee206c424787c50b5e16b41088f45072e25cc383421180d2019c7948059045a09ec4674145895e142c034810100ca3bc40ae8f6f01d2019c794805904223dc40d8848f028a3d14441827b20e6233c39541458a1612bc080806500d23bc40ae80fb084e3dbc07482111ee206c424787c500ce3ca406980d101860e5c4b981dd030a21f40a381450a060bd445484fb0e0e1a3c16948a9805200641fd92e50a8521f6257850b00d2109c080803b00ca3bc40ae80fb0eae410c09184e712a11f1603280691de2019c7948059063e3d6414382fb10fa4182108c50b00d201947788f6f00ce3ca42c38211118e26a445487c506ba0bec18f890e8f8b01a47a28f59072e24e41c687c50dbd22a625780690a163dbc2c388c700ce22a4794412592a2139c092450b884e07a4285494b836205120f4c6eb005200644a885dd09f60fe4315864f03d1142e25781011296142a6dbc2af134f0d5c1c7450b80d201942858f0492e7034c06180290032222c16886570caa0fe2443c39b01a63f0434792fd0b5a37fa441c06900ce4b74794488189f60fda258c577090512be0348063020238b44b9806900c6019470680fb1102391c97e806300d2019470683931c7206bc0338e170736389413d82fb110603ac257907b10da022470881971bd912be0318069091e12bc24584b11c9239144d3854f110e07a2440c06300d2019470680fb1106034c2bf81d30b5e16ac7238e491b6e22046e18dff1c49370e031806900ca38340d8848f00ce385c06980d104f603ac83d82f505f60e0c71c4db780d2018c0328e0d0b5639240d88e47091e16bc07d888303a615fc0338e1701a6030c2978db71c22022c6e18dff1c4a03ac436907b1c720bd49074dff91aa1c1a6e1c06300d2019c70b80d304f60a2471290ad1c9536de03180691c8e06140338e17084e034c02c81971bda1c1c044803f01ca4c4471e914d11aa1cdc712827b103d220e033806900c6385c0328e0d01a2030c012910503ae) (ReplayFast.packedGroup 6 0x133c7fe50e98cba43a29f6c5911d854fae387857f0e0d4fa63f387f4a7cf410493053e58d9e1acc487c5c3121d4f8e32783e508f94f8699b8036a7bf05ec1a553dd8d824f3a9edc3df0a014f6626a85010a624f5e02b83f927ab00d410353d38c763ec217cc2f90b994f460bd8ec30b2e48329e7c63b277d4f363278486a7971e743e153c989be170c99553c787a249b470053c589be48c29e1c6490c762fc28b1c71122c54f0684584c485f320a417c53bda77a1b7a43cc27910f14a9635b86ed25492f3e324863b179d4efe36c93bd90b2271e41289c6a7770cc417953b9905a1e347cb53ad865a4eb29dbc07304694dd69ba8d92a76b1f8c41553b3904e206a175c2eb26654ec62c293a8a75f20a44e353ad82620bca9d5c05321f52f865f086390c7e18ec5f153a98c9e0ffa944c5b50c65496694493329fb31bb47ec9258a74f097c9d2c7a110594e8e0bd82dd26f34de438c48218eca2082950c8530b6a4a829d0c5b70d8a19749cfc2130bd54a0685e83f8a4ff49fc940539d984a28cc0a08d42a3eb1adc8fa539ba352174298bc3d1262d4e6608c84eea72f03242cc537d82f64df29cac4df1f75385e1598e16a72704440ab539186ba08dc8e5538f85662e6a9c6c7c321254e2e1ab883ca7130d5c96986fea70f12d42d15385855a19fa9c1c4df0d654e061568e16a6ff0cb4810537d85ba3fba9bdcc9d06ae2eda9bcc1b9241b0d3c906834aa6ef0abc33f4847905e211a692c56d1a494dd632e8d88a6e71bb46d853718942116a9b7c6ed10791c5e38b87cf07ad4db60d2936b81de02ca9b4c699252d4d9e2de922ea49b493436c4dc39b8618e431f8bd0a6cb0aac1c4536388aa11f29b0c4a10b31008e049802306994d7e1748348a6bb1b0435e8c44a6b7055418f53598b6e197431953578bb61c1a9aad34d03720d2a9a9c28d01e20b3a1a6c34b069a02541745351812602541a642e985d20bac01b51978126465a91bc08f246d4d3e06d80c9059d4d360d280ef03bd4d2e1d9845aa6934d2431e863f178d4d265f9864b1a7134d669a863f0c722fda5e0cbc10c7a18fc31c8bc2a68f4d1c31e863f17894d1e5f8864b1a6d4d1632683fea687129c20e4d359b5e19145f94145828a2fa25e0cbc11a6a192c5f7533f8ad615a455c4bc18c8619145e04be1a67e19143208be0a6831b04624533f9b3619245f7533d809a02ba7c3c1530a5939367c38f8d0856393299dc56b03194ce6568864914f14cde36885c50d654cd6039816484431ab43548220a6670d3c1a59331852e0922110c2210c154cbe1e28500a65b1b0409d4cb9997215ac551532b8d9e1aca994c63b0c7e29da975c63b25d54c9e171837706914c962b88a60a6474c8c6948571159d4c8e2b4856b15794c866c185691a614c7e2ba84d7263b015c0298500a6370aac7de50cd8ca2433298cc64910794c5e4b89258a6230f3c4c8897192e220aa986c2230c154c261e883cf19b54c0e02b83faa60308dc1a752fd87a247f297dc6d3257d4bde07780aea5d718fc5d152e98d961aca936d26d10554b9e2b68852a5cb20bc42b52e18b661af47d852d985c64b5e3688324a5a71f2c84952d181ee45cc16552978d724a5a962c141257b201c3b2815ea577013c05a52a5a54a2142757c5791d5d4ade1df92bc99e7184c30f8cf2a4ff18ec93f52a5904e3802943c2e306da0d2a940d2810c92191c5e0528197c2192c695527f8c7e18f45de527d809e02c2938c63d0c7634ba936c80509e9495635f8cb2a4930f042e3524389ca06042ae5203a40613d291cc3b9093e116a907c63b107947d637685b50c761c828f7c29f0d2147b6364860aa3cf1b3c30551d781b20e0a7fbc59d1fee1b62097c58107e204ba8e9c35f21ad471e080895ea36346c436f51c589be00da851d0a30db146c62c288590f5e475a8d4c8051055386635e8e19122d46662518672a2ff20f48bec8590dbd21f625e887ca2f720dc424867ca2a700dc175914d89c21aca883c63b0b6a441c4c8512381d6430a88ac0d703bd442e7fb86dea20f482431a51038cba3582874c4030bd143961f48486a1af474c7d250d3836a0372866c2c5120542fe37691eea01f403c0c650a18d6e4282856c1f3052a093a855c1b503b94286376863b214142a617d8f30a14316d48f7506b81d24ada48cc571123141460d59050a07b03a496c500581e61d1a7ffc35325493fe614190aa8e3f03a438f487781ce21da700c63b1c013e4e07b8f929fa706b40b749918c7626427d9c49b24f93d36072914c9e3b0a449384ef383764a0276fc64323893b76072917e84770a0c11d4873892e21ca438c49310e121ae142886a90cf00e44334eb18af23ac24abc05712ad236624588d89177161445d4ed9852642b276bc1b702a93b4e31d92589d9f043496949178c72245a766c1c721413b1e2b3921c9d8715e48f34ec1821a46a2427c0e1109d3aee14a8fb29d73007c010824901b6116a759c5e50ce13ac60bd855e9d5f05ec2ae86b1069d392e254829901b91c9625285171e351b7639286dc9c8b07ac1114e3f922e20dc424867e9c7b192490f4e33851e08a270ec1eb044d38668e386d89c2f1a0470ad2490dbd384607386709c1f1ac41924e078726483a38cc2dd069519c633887189c0b079495d4e0187a249626ffcdf71bfe190c3208d2a9bff)) (q (ReplayFast.packedGroup 6 0x6d486e49178cba530c48b552586be548e37783511f79548628b8fd4aa3f0c8419281c3284a3af40aa425986a60962a8ed1fd124d0c56359860b03ea0c52a8dc243069d450e00f9142862b0a6c18a8222816b013405a551986ae0e22a8bc0f303b145a68b48036a91712a4a455477838251daa50c2132941545602d805d00c23832967c3a9089e4b3c1eb551389525402a88c10702161572a87c5830a01543622b83c2a8231aa4a084eb389363acaa85c0e100f1542614c824e8e533e6c1af8728aa0f1ae42b7883caa0b008404055038c5e25624c7c98f01b9540614f8672a9ff00bc1fc54fd80720272a7dc0ff028d53e607f816aa1df07e412341f383e643baa7bc1f91ff553d636b862aa9e717cc35954f1807201daa74c01d29d153be16c833ca9db07040c154eb811a022c73b54e980660fe2a73cf2905f63d62a72c1f3052a088aa71c1b7269906f608681bca9c3127c1dc8424a9bf43eca6ec2db0656014c17954db801e00547d0446788ce0982a6cc49d0cd5535e0828156a9ab070c0ac54d38916131aa68c56b120d533e16e86b2a99b15bc08e84f4a997190494ac6b7252a1a5c34a8720a99304c481054c78d5a15742b083c126e153162bc83fea75b0b6c9d654c388be19f277ec581090d17a677e85e8a983196c86654bf86564082a5ec355107952ee16c856b06aa063c1af877320f20cf28bdd17b0c6152e602b9454a5431adc95054b780ca0d3408680369f2b1254247849d1f29384613d8e109a6f36743238d36a96b09049be54b3836a060aa58c64f0cae0b32878c0eb21e141360dc904c8e8b016c3a254af8bfe4612a56c4930756101aa55c3990e0d44de0d89136926f15d449b47e18f5e1f82a54c0e700f1529e81f821e842f085c2f554a58da62672a51cf610bca3d62a50c2d906013fde2b38ff6a93f15bc36d549d9c261794716549b8da24b7a99dc359267540f6246903c9ff306ac7fc54518b0e5142a34c57928d14ffe05693fea7e718ec9f953f98af24fe2944c63b25114f8e2c093e29dbf15a476f52138ae6484a8b2c57922c94c4e0828ed6a4c700d4931530f80ba4c4a8c3c6b7261d418602e9060937f122c8c3448180ba26fa23fc4810e0a11faa4cc42f007a01da98cc6b726314a4e35b9292a92f0b0c15e80dc9fe701547f98134a92b011c0405493904a1742a48c2b31f79523e02a83f6a91b0b84179548b852649aaa44c0d701b219caa43c091012e1212a10c14f064945a6a0b9420861b0c3435940238126025406580cd22d2008a2cac5790b29521635786a7064552062bc94808b2b4ff42b08595038203729aac2e90b064d5401b5483818e4452a40d035287200daa21d44319a151fe26f83c2a7071b4c9c15433840a50caa3dc2db2461517e18986b284b308e412c52138b22484a051c64d27d6028a97cc4031af90fce37786ed1925028e2a6945f0af2028c09881a5036a4be42bc8131232e51fc1f7947b07e607fca1c8fbaa8ff51ec280947d89b63eeaa3dc3e309b214028a6c6cf229951e60dc914903bd34a606080cb03bd344e6898d550ada34a2a2ac09728a951de0e3834aa8eb05dc09381a4a8e7159c5a45471a82e2652a37c5670b4551b606080cd059551ae07b81dea8d3049c0bc81a4a2cb05e48b2499589ba2652a30c0db28c1519e025807e837b06f40aa5465855608d2825c0d72095518e1a88b98a47b452491e546181920b2a7a6c0411e99517e388945d8c9a4bb2a2dc1ed0499516616e82f2a8af0e4c38c5455876600daa29c0fb028d028e05187110c9a503aa28c4951f11513e9638902a89b0a5c127544b8c5e08f2051c64d0bba028c2c181310a0213549f5854aa8930c9419081c302a94e56a20942127294d961ab9364814719349f580a2a6f70a6c112536ba6c21582051d36b04061834048804f03fe4dec7dd941d024e50e427281710146077aa23c29f0ced5116252841e82e305c4a22537b91d204049bd5445836e045a28cc51917f1510e64b835f189945fe35a917ea6d7080c2ee864d0af250fc9b541fb8ace07eaa20c2db132950fe22b847ca0c7418c18f543d8c7e2db29b5c02126d53d4e5e390931671389e7138f5308563d52a1cc57909ca05e4a1c943ba6e21582a1cc57927fa157422d81791fb905d60ba855ca6ab04a40bb9354a86f0d4c1ab8c5aa8673eeca0e9432a86b1b44a0b86b2a867049c179537b84a2339c9bd8cff19f233c468285670dda18fc35e86daa8630d7c649542f807601daa16c64b04c150ae41a8632a8530ec4a0e542796022c4c1af8b22a84b0c94a11c1110d6514666d88239192d144628885191fad5086369914ca83f049c01b541d85be0b8401b541785ca505aa0dc3070d65506629085150d65505e1738036a82b0a74112400380be000a9c3c569270d504e0dd934c9a27159c2b48d12a1af0d7c1a890d6a8231ac4190540f83461c1aa06c0ad11c9502e1a8833ea8131b34a0154078afe4802a02c10902161acaa01c2e7064150060dd8598a7ff16148d753fd8af2156a9fdc6eb1ecd361e5ac82131b0d4596272855c9e071afc35e8d7486df0dbc8b24eb1a3d63ac4271845a9dff47248e54e0b9e06382c2168efe91d3040447453f982f615829fbc0c7018a0e0a9fac3b108414fce2da8630a7e30b749ddc13127754a9631d856d25494fbe3768d649ffb) (q (ReplayFast.packedGroup 6 0x570e3178e5684430b941109336ab3f1244145906eab3739740d98e6701ee39740d78e510356394c0868785073605542c881deaac7126c2f28408a95308b4a54545f85ce0444a2f544b8f0a142a7e0cfc103663974acd82910f0a22a27e0c49b050a0234a2595630bca3f02ab1c08d050a126ca2580612a0a1d2481f874b0fbe10b43c295c308163944281928b1caa558c0ac544b80c254143a4903f0e961f7c21687850bc22154ae1840b002a3944281815905ea087cacf466b8c5e19aa814c28528953f069458e5489031204203486d85ba0e123c2d0290f0a39944368e6101b210bc72f91850bee3f0473447859cca1e1424795c49db31fec26248838a3e39423c2ce652a0a220c3c28e55034e420c0da81b91bc2394c72e808b050e1d041168e5b1f82396476c8e68aa0b03a4ac648838bc221b473088831bc21104a82424984c60922a82c86d1cc203640629505083d220e2f0886d1cc239943c28e5500be069c06c95cf2b8e107c90583a50762398c72f808f24a600f483790c30fa619e41eb8e5b0b92220aae7c7851caa0a1c0dc8e5cab9b461472f55c790da10f4730486d90da571aae5c077000e1022ae4c42922c13f0e7e18de090db399424687851caa420c0da81bb037237847298e671cba03a4283886c8e530d4439447bb83f2093a3c2d5c921061e147348e510f763782ae4c0d71cb60c3c72255c7836e3942ae2c1bb1ccd40a68148de09fdb15ec2804fc1ab52016c0db81b5037606e47288e531cce39743dd8e5b1caa3f04ae2828b0116069c06c874b10da1efc28185070cd239842f08fec8f77396c02e87bb2b8b03a473255c38a0e102a3ddc1b91cba0a2c0dd8e67093a06d4729808b034e035c05f874b0f761efc7e086690bc208a494782f51ff2395a7e0c0d70cf23f0472c95c18cf63992adfc00f1cae10342f0928eab7b178494555bb85ea088aadccfcb1bc156de2538424ab6b1fec3af55b381ee43f2ad7c48b0752113aac3c5e11cca0a5472b808d051e396414e8e6900ba09dc07584910cf63e8a20bce690cf6124407585e104ee036c28184172b5e394402e81af0296395414a8e572b0e4a120a5c1af00ba0bec005906f20f641fc008821e8017002c006814aab630a6cac78e54ab5f106419351238cf6448aa11c10f284556b60a98e50ab57140c283815aab53124473255a79caa419c72d55a5885a3992ad1c08d050641baad0c48d091612447308e631cd217dca70559f9cb60c3c72a5233a17a48caacec0c7019219d20f9c27704f209ec13f8e571caa07cc734559b8722396a0adc15b1ca156660dc88a8ab2f0e6c72d559581d201e241fc42d085237847e48e5e84a7563c72a81eb01d61f943f9883f0fb2205424d8061085a132c12985e1251e4a0c72b829b250a39740d78e51044e21e61878e5a84a710b424d8855218a102c1298e630b1221e47334799850a08f43cc8664a5df0a3497743098612396a21dc3ab0752398472f843b010937d60468df4ab27489c72955919cca563eac5958da1063782ac5c0eb051208b42168eb2ab131234732533181d63992818c27b00be3e8481881e303ca09449988e56918f231c72d504780020034823505fa0be39740d585571ca5417e250944690f3069c246887908121f643fb90f108ba4dc42ab80331ca606ac0d48e5d1ca20c640a94879834e0e941d393711cbe15dc23885571ca606ac0d48e5d1ca20a6ca558319070511b6ac28e5a84a7003c13f867b01d61234030874b21861fec3df84cb0cce15a41d583a7075e005400780eb091a01846dd8dbd0c7a11b43f687ef106a214c31a825320be0d4443c5587902a19a2ac2d111021a394c0d595839cba0e4c9fb8e06ab0317941d3849b081955fe2d5852ca28f17d48a3557d88722352abdd0212af3014c09a49fb93f655de3258a2caaeb19243238bc6aae7191c4fb5571998e32441af8c44aadf3104662835f191d55b628e85130d6555ae5d6956997120d7c5cc4a11940e284450c45ed8b6617b20bac57902e93b6eab48edb08c63992ab4c46508be398a895c0e92256534aab3c60b0c4d559622f94d30c5e1fd43f3844eaac70bd443554d388be534aab0d08b098d557e83284810027004c203555d869e06fc1a4555b8226060aa9bc5672a6d32ce6178c7906be32aa63ecc7d18660d7c6594a7186ae0d6453855598ade15c4686555789aa4caaaaac79f04b9402e25c85a29f373e948058f9aaaa7006caa8c02d040d485e3879216a85715cc383479b84b208e4a15879aa49f191492752a7812202549534ec582ba3b12aa5c0cd0196552a8b3c0950126459aaa7d12f112555362cc85730ac1552e8978380aa9313fc1fd512f812a024c8975547a416120a1ffc65107fd5516376863d0ae220f2aa1c03309c646e4a76d4ed0ab5497692e8ed2aa835504121935eaa8300dc0c0834ca35f0f7c22b91aeaa7f11542c9855aaa7b1bb431c86daaa770d6c2b5883ca74b190433f49658c9209849d285ca903325942b388189f5f3ebc2e7525f81f606c40a3414981f60522498c64124bd11be323846f12621742a9cc17b250d54de2b48a26aa6b161c80a5041a082172aa99c0e5295a11848db5531835e514aa97c0e9293154b60f694b89fb318ec7ec552b8da20ca2a94c239067d549e8f384170c554e7e362939ea49b16dc32e924ca987) (ReplayFast.packedGroup 6 0x114c2948e610f2a399c8ce8e631fa6125482945298492040c734829d1caa14a414c8e57003a031c1498e590bc6438c17a878502b209240818e69053a395414c8e5703ca575c00e82931cb2017c0868e53053e397419b9331021e0bdc045811101f200c40b7876f20b61e5c05f823b0932094473382070a5645422f1c22d2b7114a612481031cd20434729829f1cba0a6472b833705ee03e421d877e88a7040c7348111021e451a081c2f704920434729808b0222043caeb81031cb20a3c22985e30a523f7c73045299caa017c24d85288bc709240818e59051e395402f82f7021a394c04595d708a65784294c3ad0e85114e0868e530492040c72c82911cba0a3472b833705ee03e421dc76902dd040e0818e551cb6043c0888031061e53cc11341038492031c00e8103045a56446f0885d1cc1040e99882490876399c24e81031bc2564473080c720d1040e17b805f021a394c04595d720de1f643a4903f0f0a114c73085e502063e7c00a82f5081a140c0ac445385ee0434729808b2bae092406d8111021e00cc2298505884e3e62229c7410e8a178401e95cc887756a4998958d05ee0434729808b2bae092406d80330f0a10ec73085e51f3e0bd4899443b8a52109420e85e10673109c3a042f78492036c063810d1ca604440878033004a00ac0d681ab1cce39747e890831e3a0a6c7348de11cb2395419c8e612b163992124c10d1ca6044408780330492114c73082f7035a399c19cc5291fbe109217bc02b004a1e1412480dd248e141473495b31cb219ec248833901be0bdc72e95d91caa0434729808b2062114c730843b1cc61784291c51f29c1114e2828e69067200ac012878504920374aec8e552bae037c8419247107e3acc6f0443b8a0a39a424b802b004a1e1412480dd01be0bdc72e95d91caa017c0868e530116043caeb80f908a6398421d814f0a460e147338333035a414c7e9443b88a639842828e69092e112c19c802b004a1e1412480dd01be0bdc72e95d91caa043472981112bae03e401984250bc210ecaa68e6688a7141473495d91caa1794229450584920bdc72e8111021e451ca234453867200ac01287850492037406f95d91caa575c2499083248e20fc3388de08877017c04581ad1f3e02fc17a905b23110ebe1998fd2867300ac01287850492037417b8e5d2bb23954088810f00660ce47308f990882378411683ae867300ac01287850492037417b8e5d2bb2395419c8e692b220ebe72c8e5b06160e449fb4339abb239541248111021e451c33a86891cb20cd6116958c84930bdc72e95d91caa017c0868e530116043caeb80f9003a36ec6de8489075a092472b843b1cc218b473484a9094639947338e63035a20fc1d580bf20de1d2c82d87d90fd63f4c0b583af295a114c22683350672178c2f385048c5b564472c8e5b069e45e221dc62d2bb239541d682491cae079424480c905ee397402f810d1ca6022caeb80f9094a127c2538e671cc639a40d6862f0e961db43f5833310e610ec6f0822d1cb645e472c462d821a04443168e61094a127c2b1462d9cca576472a83ad0492395c0f2848900be0434729808b2bae03e46dd8dbd2b0a39a425484a31cce398c0d6883f075602fc837874b1f42416c3ec87eb0bc6179c7e9816b295a114c226833506721416282862d1f6956160f28489021a394caeb801d020617943c38df50fbe06b41d78e6707560bf62508e6284930bdc72e82491cb60c2cac242498912576472a805f021a394c04595d7017e416c17e8e692b6e127c73095911cb200c412443af891203242048855075d56de0868e530116575c24495d91caa017c05f905b05fa39a483787d9019203e400e80311cc6093c1998fd31cce12947308e650bca0eac8628409075f3784213808085fb03e401884a91cce576c7e942f7821a394c08780f900620d7417b83af20b656dc25482fd1ccd56de17b8111021e451c33b82f685fb3f4c19b82fcab03116c2bb855ca33b5754adb4a4bab1239823cac5292b6d0ebe17b83ad021a394c0d595d91caa017c0458111021e575c05f83af1cce3994246848b1cc2398c294919d29c10ebe2478e6485ef0bdc1d6d5051cc90bf6aef8e5685ef39a40868e530356576472a805f0116575c6dd8dbd0f2a57843a4906f207e1f64af185030a3e39842f295811f66103472f8427002a0ebc1d68fa1043e0bf417b94671cb61c6c6f0885700e61b643758a4aabc70434729808b2bae06acaec8e5500be57843a587eb0e9240fc01995e30bca3984a7084211cc610e473288d91cbd578e1ae95d91caa043c08680310f0a577c72b8e0505ea0562af0c10f021a127424d84971cce3984731852329c11e563c287950d9e1b440ac4795821a394c0d5835d2bb23954088810f003a00c435985bd2bbe395c0f283370f2a08ec12882068f2b03e43ca905b02dd577e1a5824eabb321e4aec46098c06182435955db8666093aa79c78502b21b3ca7955d7abb639a4aeb85f92bae09dcaeec0310449576eaeb82770062088c1458e5d0612575aaecc0310445575e72a827b1cb20a1c72e8277209a00941408e5704f639641438e5d0066007401582e9068a25ca8c4d1891fa55756251927aaba706ccac2830b1cb9231e0d881ad0366394472988c71cb957463c28154ab9f055472855c7887a1082ae2c1eb1ca9))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6408a8e55010239847cf821f002a1024039958c8613045472a80811cc2040c728805d2bae179417b906f0fb241fcac8821f1cb200542048e65085a03d46f042f78016399c05b82f71ca5079e0058e67016e394c0f382f7811e14a20f3c2f71cb2031c08a8e550206394402e95d7003a41bc83f81e71cd20a6472b85e321c50bde08a8e55010239840818e5100ba575c149828d1cd2395c2f2808d2076381208ac00b1cce045414a8e57053a39a404695d7051e396499881031ca2017414d8e5d035e1d2c3f580b71ca60204730855710e2398a08ac0b71ca60454019801d004a00ac0188223044a17cca1a41698b361312005c031001639540b4829b2b76002c72a8169020639440d880811cc2141c05b8e532bae03e41d6907b011a395c1a290ac82d339740408e6101f2040c7288169226e1d7c3ef8759001639540d8850700ba575c1d6907b2b4656fa0b4c00b1caa0bd40818e51036200c411395870445002e0818e5100160bec0b48e5c8017020473082f71cd217940818e510362141caeb80f9075a002c83d416982d239640408e6105ee39a42f283090f0a0bd42858e5a8613020473081031ca203e414682911cae397417d8453226d0bde0b48e59020639440d880811cc2141c05b8e532bae03e43c28293075a08ac83d82f505f639741cb80f706f605dc0eb422b816e394c018808d0456395a0b4c1692b19079e04095911cc105a699881031ca206c40408e610a0e02dc72995d7006208b40b485e51cd2079c0468e57053208ae0c0824e83cf040c72895d70362396c0408e610a0e03e483d82f505f6560a0b4d1bb29b6103205bc0811cc256240b48e5d03ce396411587852662040c72881a901160174aeb80f90e861da405b82f5070a0ccc0b740b7811602dc72a81031ca206a40f38e5926620bdc2f095d7066a3e7a0b4c1e71cb202dc72a81031ca20bec0b441e783ce39a4012802b0f0a0a4c1d690d503ce39a40818e510352022c0408e6100ba575c24484a309521d2c7318e671cca1f7c19c42f783ce39a40818e510352022c0408e6100ba575c72c933106121d2c3ef82f7094612a47318e671cca0ce61d58507107e101a17bc78503ce39a472c822b0056009417b43099cb208ac0f38e69004a00ac3c2848905ef4b1c06e424989523bca0b4c22b266200c412482f702d2576c72b42498102292a115d33103ce39a405b8e55020639440408e61053e0a6472e8e5705f6562417b41e7816e39540408e610492079c05b8e55020639441488e5d05f60eb411541e7875a020473080b71caa079c124d5911cb1079e0818e51016e39541158e5b05f639740f3944a84570204730849b020639440d495d7011601743a587df0e9240fc05b8e550bca03e48308f9f043e564400a8e590812109c0398fc283cf0204730849b016e39542f2810302ce39440d4808b00ba575c07c8dbb1b7a0bd41738117099a0eb43a4874b20c241ec7cf903f0fbe1424ac8821f002a079c2048789276d02de01880b704564cc444d8e588457059c05b822b00620c2414a829b1cae397412482f6861302dcaee422b810239840818031093639a414e822b05ce08762728116816f00c405b829b0612088a05bc3ad1cba17e473480b70102398424d82f71cae05a419990ac82d3020473081031ca2022c0d480f92bae41ec2838e6700ba1d243de87430ed20da410e816885ef020473081031ca2022c0d480f92bae41ec2838e6700ba1d243de87430ed245ac88d821d830a0e1c84840b781023984734849b020639440d4808b00ba575c07c82f505ee396499894e50e86395c3b4833702dd02062208de1043a178404082f502063944aeb8033004a00ac3ca8e5505f6397472d8339016e06c40d4813d1cce394c2528393022604549138f1d1cae39640f2822d0436415c395850500f50ce60818e5101021e5472a8e5b05f639742208de10eda08742f082f52bae1e1443983390f4b142c72c4339820639440408e5b05f639741c9821d0f4a180430284a72bae4cc43b685e1088237841168df51cae040c728808105f6397443982f500660074012802b00621e141bd922722a6394c20e808b06711e96aeb93310eda08742f084411bc208b46fa8e570206394404082fb1cba0bd446b90310f4a022c1c3959291af570473447a5a66240c415d800d11ae1e92439c291052e396472b9331045a37d23cac5ff04391106220801d00fd1dbe732848f1ccd1db610e8e650eb712443a0c5f71cd118b633c867b226a39a2304c03d225614a62ab8e62843b00cc10e843d083d10561a28e56843b020417a81031ca200c406d80c90456395417d8e5d1c0e396a040c1031ca2575c07c80330a521224252849f1cce398c73281b1011e541483d85032b8e14a42528e670206394424481b11cca541407c95d7093e398c047907b0a0601743a4903f019200742f084150102378472d85ff0dd639542a585491c0a08742d684db1cae08b428089571cb114a67328033087a107429485e78a2e399a294d505006610f420f85e1083a138428181031ca2575c07c81b1091e41ec045800b1ca63954089860880f314a403c452b845a52a4294c0050431114e3ad8e0485ef0a3c01895ba84930bd41134103abae03e4019810d1ca6022c12482f7020639a4149829f05320a7472c8e5d1cae3954998833700be) (ReplayFast.packedGroup 6 0x77414e82a3041a1e1472d86eb0c4e18a432689030d2216bc0ef422b841a39940ee82951cae0a7473480db016e4cc48418de1295e17fc72f920b0456398a106c1dd03d60334033800b1cb610f4730820d05ee17f4124420d9cbe420c6f08e5b03ba0a7473484271cca124406d805b074e0bf470e830f1ca208343ec84070a06141c7798e6685fb420c6f0805b00161e142f085f310aa040c3ec820d1ca10bde033800b1cb607ac70e831104930bb491941dd9cca02dc8418de12596398424692830bc217e4734827f0cf6094c33440b79cb202dc0ee8e550bfe4a2a0eece651cb202dc034878505ee0774248848b1cd2398c149809701b9077617e82f703ba395c140808d2106378472d8e652a0a396405b80690492016c3c2906f20fe381417a83351cd20a4c85380dd10b60e449a843359cb209240ee8e5705023994a8290831bc2016c17e808d20de41fc70282f505ee02dc034800b0f0a0cd4731809701ba0a441b4ce5d06730becad643359cb209240ee8e5705023994a8290831bc2016c17e808d0e961efc33542fd85ee077472b81e51cb6396405b806904921e1405e959b05220e4406e90a705a60b2c04b8e690cf20944731862f0f310bde0ee8e5703ca0a048418de11cb63994a828e59016e092402d80db0912129424f84a71cce398c73482f72ba606c472842f78c5e02343a587490f7e1e5c33290290cf2094416741dd9cb639641cd92ee816f07747308249210637843c28e652a0a10b424682fd1cc643143ec87f7016e395c04a90df21b2395417b83390cf2131c4ab925285ef019472890831bc20cd438f828705ed0cd60d782f6816f398412490831bc2399417e8e63218a1f7481f8369016e39541408e05066a1c7c1cec2f508da394205bce610492420c6f08e6505fa398c86287d70fce07743c280b710e239a21b4c2fd1cc639848418de11cca10b40ee878506d2395414790ff016e436416986152a0639a21b4c2492106378486287d70f220794140871f214e396c734959b20520a4485942fd9cc2399424690831bc210b4a8281dd0492016c0058785012e436472a82fd2b2e0ce472b82d3214e396c1488e691cba566cad187d920fe102c435850302b70bd417d815a86731e144e790de866b12348418de12a0a016c72d83911cba566c17d95a320fe381217ec1dd0f0a025c86c8e551cc2092472d82fd058a401c1c880270032019472e82071ca20bec306832b12290bf63448e691cca1a343478707210637849778e571f82153c73341dd9cc209248418de101b6122419a83392b2e429c1698e691cca19e417e8e552516185430681dd1cc612847338fc125de395a0eed0831bc210b4a828785218a1f643fb84cb29a6131c2cd8e5f08ba0fd42c181dc85fb094424490831bc2098c72b8fc103ca0bf219cd59728c10cd606d8339059e51843468334867309c406d833885fb1e64733862f05f90ce6383868f05a60cd61ce8e5a861310b4aca42f7872e3972124ce652b2e4bbca829597214e39a4ade8e550bca39842f0843d2416398c24b808f0512420c6f08e5703ca08ac72f83b1230a1084a2294611cce094481487972582220a115c62f092e00f42178edb07524b3cab285c9229d07d60fa8224843f1f943d141e78016574203cc48d0852448200bce611caa09ec03095050912032400587852b1e39a425184a91cc6399c04783ab107e005c3a4881f20de40fc39587d9080e56ac17a8079224a378200bc00b0f0a06c47289083002e3784a5687dd0fbe40fc39a81e700f10836a82829b052a0a7472e8e571cd206bc046959e83cf0bd40a94115845a09ec998805b0bc2411c3ad881e820705540a985150a42506a05bc29d0bf243fa040c3b12af9005e005878522bd002e0408e612b12399410680b703ce39a4115800b1cce0eb400b81151caa020473081031ca20174aeb80250056420ca45883f1bc2396489e821f0fba1f7c81f87350a5604f403d421f8102398408a8e55107e00ac01281e71cd2002c733948b1cb208348418de11c2217840818e512bae017400b80b7075a08ac89e94ad20be398a106c1e71cd2045472a800b1cce00940159083291637841168e5883cf02dc0058e67004a079c72c8e65002e040c72881151caa0eb4aeb80811cc217940a58e5d005649ac1cb80f7107e1284a3082d31f66398c33c87dd102a098cae1866483cf020473081152b22395205bc017022a39540408e6102063944aeb83ad016e39a42f2814b1cba0a4472c95b11cc902de00b81151caa040c72895d701f20a7c14c8e5d1cae06bc17d90ea802f0eb40408e610206394428181151caa002c73380250056005c0d78e5d210616ac1248de11cd202dc732958b1cb249ac1cb92c8816f036c7794017822a39540408e61002e397405b8291053e3964ac88e68816f0bdc0818e51022a39540f38e5b02820bd400b8e5d0102398402e95d70f0a41bc397820d016e0cd43d240b7822a395405b8e530206394402e95d7006237d472b8345244a489c9328251070e40cc72c420d8426100c03d958c83cf140c0058e67061209247344017810239840818e51022a395402e95d701f20bec0f3822b20de1d0c830872f20fe087c2018405002e01e4ac64017822a39540818e5100ba03e400e820d002e01ac7e68de0843f040c72895d701f2418402e906f20fe)) (q (ReplayFast.packedGroup 6 0x162bb848680071a241664001802e03dc72c81f3000239942478e672b12398428b95a080030004ad38011002e030c8418de10016000c923800d0e560a5472f80050f0e41fc81f87df002a02340478e572a5a398a00ad0831bc2005c00a8e51248e0a5472f80df00b641bc960815b1cce1c94730842d22760c22002c011002e420c6f09247001a1cac14a8e5f00ae00140008e5b0726086417a914a800b420c6f082951cbe005c06180c10016078c002803706120ec4730400d8002420c6f080151ca2000c72d83930022005c06f805b20ae003440f820d0352438c7298e57068a4522006c08d0116003472b8e530f8a0862001c00100060e4c72d400380da39640088001002a394400b80c7210637843c280b9000606a40d88e531cce491c03d872b20ae0454730958b1cd23b3417a838121c6105208ac017002a394492381b11cce06a472980110002032406180c1210637840058555022a050c72f86090cf61d04316414380ae0ec401b81e31fae086c29385e12261045600b80151ca2491c0d88e672106378421787251cbd01ee00b80151ca2491c0d88e6701be420c6f0949900f6397c41f87251cc1000e0368e5900220054728801701be03248418de100b6207c837902f00061cac83f80050a0601ec10d8427080617842118e6081730054728801701be420c6f0808d011602e472b8e530f8a1d72036c0f7002d004600b90831bc208b40a14001802e050c00090831bc2004411695c503b9004600b80df2106378402d80151ca239740d7822b20de41fc3ac881f0e56032408a8e5f04a6395417d896d1f3e14ac0f38e650bc201b4008830925723984281913084a7000400b80c71c8908ae0008e5d002a394400b80c70186002c046808f001a395c73181ed2972397c0ee81150e56415c0f38e451ca9079e17d821883bb005c06390831bc208b41118e54822b005c8418de1052a491a000ce5d0002045472a414381ee396208ac1150116394c0478e63011a395c9478e5b0be61b4418285590d65045600a8e51035e005c06f80c72106378402d906f0fb2399408a8e5f25964a0c73085e100f1045600b80c30182002c72d8305062207ac919400185ea00547288e5d035e005c06f80c92106378492380f71cb208b408a81431cbe3c6c730842d04560004006918b2951050e01e8295085e1d14395800d20ae086208ac01504121b4c16d8328802b005c07b81e704a6079c28181430e561f540ee8e59022a395413d90831bc208b482b800b1cca1234203801504320bd488841dda10656946f0414380161e140a98e59022a39540f3850305ea050c28d8e66828709ec8418de1045a005c24c9247107e0c242958007231e1e1a08ac00b0f0a21e40a940b78bc2102a00bc0171cc2045405b84a5118e399a05bc1151cca005c730806903ba395405b90831bc21e1419a8e51035e06a40d88e5d1ca6399c91a80931fa2395c734867b0286083443b85ab21d9050e00b8e612106378405b81dd1caa08b408a83351ca206bc72e878500d248d472b82bb05fa1cac82b90e3028627b219ac2bb03cd0bf615d8e65002e39848418de1016e077472a822d26620a5403d8e5f084e0bde1d8841c8577045400b8e61057639440d885e68577005c129c51f1cc104567328115002e398403480b703ba395413d90831bc208b4998800b0f0a0bf472b82531cbe00f421782950e8a1cac047800d20ae398c10c849f05ea48d41b4425385fa395c04a8e65022a005c7308069016e077472a827b21063784116933100b61e141d8825320de023c731849f246a037472e82990576178420b9047084e3f5215dc0171cc2023c731849f2309094e17e8e57012a399400b8e6100d202dc3c282f704a6107c91a80dd083a397414c841684a70bdc7328115002e39848418de1016e077472a822d2662129c24f8e691cc619ec04782bb0842178412990311cb90aee28180b703ba395413d93312106378402d8115002e398424f8e63011e1d2c40b822d094a399c93b87a31cca129c734867b05760e1c2c6859b25910bf67328115002e398405b81dd1caa09ec8418de1045a4cc402d808d1bea4a1483785e1102a1cbc14a8e5f07620bdc90592cd1cc639a4317907c85ef420c6f080b703ba39541168e650e5e0a5472f8017086e398214ac03d085e5652129c115016e077472a827b21063784116933100161e147cf82f5067104563b780171cc21c9428b8e5f1cca420c6f0803d017a005c73080b703ba3954116848b085e5654731872b022a5382106c2f500161e1409e95ac82b7002c3c28503027e573a00bce65080202dc0ee8e5504f6420c6f0822d26621e14ac58017085a123473486710bc2056c72b8095053203740328e51041a21ec115c05b103e41bc3a2913d0e5641fc002807b02820862106c1af041a39720adc1dd1caa420c6f080b7045a09ec2469331085a19c42f0958b1cd2100400b815b288e3972106c1a90362394c73391350d0e1a0c2a8870682b7077472a81e5011a12348418de1085a02dc13d822d2662016c0058785041a41bc89e907f0a06056c10c420d891a420c6f0842d016e077472a827b045a002c3c281af1ca2083410c878720ae1caca54800702aa140c8c7420d835e0e720eec0b7210637840ee8277053a39a473284910cf608ac7308253041a1784334420d816e) (q (ReplayFast.packedGroup 6 0x3479690851cca3d748d38757208604840c38f17036a4382842c0f505f93fee7648ea1007e3bd41e39459054643640f68ebb04963fec79680c701ae3d7417d90e31e2e061c875908503b21c4c1d150eb81f644e482c50e3878e43868d582f2a1b33a8476483c728b23cec86c81871e2e52cc08982f2a10b421417e50d984aa038c764803f1dea03ec84ec09d0e761d44090908305f91d4e1e3804f25ed0f1e84183c68e9b556c06885771f665072261c3db1ca50f1e86c8ec91c6200ec810818528b23bd417e80fb078e438c0908f170e9a1d4c3aa87670e62130c796909d20e63d7491f8f4889872134a728f5d22d63cea1e3cec90076061407d81210ea61cc43a8873b0e9a016c17986ab0d624084a2c81971d4202240708e69013a027c12890e109863d247b392650f5a0f1c79d929f1e59438e17982e10d6240840c28ec903a607240a98ef501f643b478b81971d4200fc090874d0ea21d4c3aa873b0e62420c71890e301c243ac04e8f5d04a254c426185032a1e1512876d0ed210638c2876cec901f640840c2803b02421d343a987550ece1cc48758f5d213a45ac79694e51e7543ae1cb8f4920e6213479644c383de015c26150e39d4238c40708ec9007e061421391111c623b2477a82fd01f61d3a870c0fb01c600fc090874d0ea21d5439d809d04aa3cec75d94f71e5a469c7ae50d985e6408486ac2e1222142ce170851f1dad42b604680891d15429e44a90e12959425699d856b23d142462b683d124da11b22ecc4830bb211f25e2cbc51a5e192c5f24bc58c92191c5e2507fa7862f9431f8d9ca0fb3fd43f08430a0f71d14305466b8d6e19043354fd98d6e3f62831c4b90d01006e00d94fea09b0394826505f87020a448f75057829e045a829c0570bba43d2826c46109163f82823c5f1230940fe2b590c6a07736cc5b982b319a140ce1af94ee958b2b142b58d54a0631abc3d1502f9eba3d0433d8f60a05335a42b38d92a04b2cc43208b34a01736bc31d8da29fa73f4c523863b149d3f4e320863914890a0e14382831e411eee35586b10f753f36a76856098671b046194fc38b0245ba7e0c64526ed226e323889a9f6b15d48d74fb388ae550a12cc63f04b117b635e85ec9f5712448784e59806239627d3c56b2381225624988949f47117cad745e38e22178a7d0c48d2b913c0632b90129db709949a94ecd8b024f6a759c5732a7d39a607094f09ccf00e4a854e6585224132011c02f0045398e2ba91d48b1b067c2c64e61811253aa72fc02f24c5165626e85949cbb0b9ca124e5b8c764c5a4dfc489137d396600e94389caf15b49e34e558c8a4e02011c01b0045394e2bb943e88d715a42354e518aee4d8a172c2e5266d38461d883bb0a0137ee6fd94529c1f3f542414e0781de3b92445c0ef11151f0602987c09beb06a4a7d4de184aa53f214cc299239136f63548e0e9b7706cc7d1487f90fe3dba594c57d151f194c1f3847c94df0a6c1144a6d8ad20f44a8e4a4ba21640924f6c5692015245632891948e2f0d7c48a45bb8b6616ec38b49cf828210524b6c6c52941256e21e88d48467084c119428f83760a3a4abc0a30c4d245616c900891af1ae48f148c7a4961b6244dc56d25f90ce635c8338910704748f248818b664e7a43dc35b0c8a214243cc359292121ce1ac885090e315bc08e86dd243921ae26b931f227d08ae388822a90d320943d785cd0df2487242ecf3d1d4a09547a548559b5a36cc32e8db09097418c0a9483f8c7619245d341758b2e05d23f2c35b013615c47d582608f8b1adc35c8ce08f7f186c05147bd80aa55223d2d4e504520a6c1a447a386460c9414d81f48f3753948e5834f05361e660df83828f2f0df47a0479589b251f23c4c2db27291e1e24684c68f0b424c584468b804e006410346858d161a1438347718ee229bc1a88a6c8ee30d5c1a98a8e8edf0d6c1aa8b968edb01a4a14475d8d72480a38fcdc71e0119c6338871f16611d6e0728039236e43123a2d1910839007e00f803102691d0606391728e3f21a433883cb16511c0e0968127121d19c64ad88688cd71bbca5e466986be3272184c309091a4c52319c053009e069211dc1e522ea08ea316c2390419182608591c4867718cc951833a8bfb0b6ca3d93e08bcf191c31e8d9e8bc71944447458d81de154602680b08a570b840ab452986ae098415782ab16e1149e27284e31f75142ea0e86b28a1300d412645058c9e1c3c7d344a98c764a82253c6d905664252236c3d103d1114e1f8888088831a6c7d8441785b647c4100814f006d105636f815f0ec62182206c6490b9a4b4c41643ad85b616f49ca439d85b60caca5f83a30642014c94643398ade0ce21c8c2af2a310da628a9146867304748f1433597ea2f7425c8bc48623025c2509268860b1c041d142fd9dea3b240ae8e30857706d4a8b428f9fce1662129c6a90d620c8a112c0d7044908ae16283a2843706d40ec42198c8216cc33e884b0b95083631c935883bb0b8c0ee41f3899e0f442b684ec83bb47ac0ee93f883cf0f142e841dda8ee4d820adc3e50a95050e1ab9318822b0074093936c81731c0c380847c80f7195ca06406d8c8a19742db879a808f123c0d9881e802f0a7c9374015808e2172008c48f01ca11840b5877120b61fac39e844d000e027a006c28f0f5a52fc165400b8cae) (ReplayFast.packedGroup 6 0x524c42c4069a16a0762013c0690c36009a034c05908860bc428088e100d2176c45140698d5a1aa403480670c46034c305411b8e222402069c0d501a619ca013c8e10e2200640138db5040d016627880d1018601640ec402981aa00a432b845a80b3046c02c88e12a72247208dc4f10a8e016427889ab13b21b044c58ff70b0e3b0a02cc8ad131613c44ec80591356159c470891d023616748ee8119297d046e470806900ce01942c3854711de1b4c8f983930235016627889ab0ace27643608fa51fee217c42b88610f161ea440e85a3125a0b64180854700b204f40d981f680b3140c442848f0b0e01a403280590b1e1374409852d017e1b3c03780eb046627021cac3950e0d1a2e32791de86030b641078367060113c6470871309e21a2c448c5ad1b691a2e278861b0d1513c647084f1065613c44708713116a22dc3838655112122de47084f1004a00642bd857f026a52fa45ac8e10e261c7ca154891a936188a278c4f11239221e08e90908e3f0064013899689e322b427885870a6a14ec4ec86c11f4a215c404899d1ffa262a278c4f10a6a14ec44386c11f4a1ffc38f899912f61ad4470871301a200940e988b70ade04748f284cd0d3a15cc2ae887b0e0e060c478839304d6472a38fcfa510b21ebc29d853511c21c4c00c80270282110c0e985730e0e224406a80c300ca00a400c88b50162116c38f48878a6a13c44cd81410a762624470806700ca009400c88e9110e074c45f8135023a3aaa474c53b131223840328063004a00640e988bf026a04746f948878a7626244708065045a221c1788ead03a6047445f44f181a6030c033806500c614d445685ab09e2266c0a08ee71c1208b477582cf04de110c5548e6d1dea3bbc232897489e33e9442c87af0a7614d421388e101a6030c033806500c613c40a08ee71c1208b42218eeb03a63bd477782cf04de2aa47368465116913c6430876310b21ebc2cd806900ca25ec4a088e9138e13c477882fb12cd271e09e815e91d3238408e81d3116d13c62cd88e1004a006427888e91d95259e47089c7072e4b724a0c06900ce01940318ee71e52384c797813d02ba13c624c84f091d3074c09a48e191c21bac4ec88e10dd623a484e835d0202250436f88630f960e344af894111b60acc474861513a1258e101862a91d323a406880c303ad22d64b189671ce622d24aec57523f523a64e488e901a2030c44f81de91d31a2c4e488e111b61bac08089410c36257436f88630f96080c84988e8939327044e489d09b7b1f2c9b249c99282236c15988e10dd627644c089c894db19747e044f18b1620443ec9161080e134427849838caa46524c0c6bd0c721974463491b8c8e29b236ec6dd0ade3fd2484c3512065238647088ac920b0b749ef48ef80d2019c0328dbd23e5238677d89d911de238417a80d10186075c86c81951282034c1c18719203605044ce48ef81a2030c0ef8535238d238606880c303be471c29a80d10186075c86c8195033e04640ef857f21a62504033806511c20c7c6de92df29360d7435d80290db2216443187af0f960e2c92d86fb0dfa23bc27a921d078a23c42b0855d15524dc2477c98311de4b84101898091c3422c48689090db2133c42c88630f5e1f2c90e84f10ada0f144828aa90a0a23846db891aa1b3034406181df238e51648108535123a250477d80d101a60dec4ec8063203610ec0a08c7ca037406c49650d3a38e0344061853b03bd42d609889212a1d3bee9828efa938f01a40338065138d3bee8e380d30c3e030c169894101a2019c032838313a2247446d82b32551271ea738efa8cfb18ec4e345bb8c72197433e45b98b7216ea84ec06700ca0cc416d952a868f1acc1a390eea1171afc360890ca10b0d4c1aa8a7ca0e7015c8d0506d852e1eea81cc0db0709211e9d088470cfd3fee230884e9ff348249f94f478c5e3d1a7d1c09321a512063d08258801f557c00784809cff02240478e7e9e93024c6eb4f3b97ee3b261558cce9d8b18bc7d14bf585560acc5fa4d5b8d6e1ae46ad4c338d7e30ca75dc48b08c2131484580a09ce30234044808f1d1939967ce85008f6f0e9c3db4e4ba70645a23dbc061093641b20b6c1ab1ff20cdc3db876902d937661ac91f49baf1acc6e3c4e509c600da5b7c3bf28f51c7e6e3871f1ce211947834aa98cae07823d3cb6f15e20abc590478f892219ec26542d181ee0e5c16847538d7a49323a6c56926491cce3778c9688773b1471443c79d7640e4190430d8946116a15bc0951c950ad604590b4853b06fc1a1955a847b15c42b68aa88477135c2728134844712448914189a82e0c32006c2f305c2408488883c728b23b2477a805d01f6003404880ef1cca3d2481082f3009e1d4c93e81ef04a209a43a68f3b1e2e023413c81a921ee38c417e803b01ce062411d83371e5a088c14e8f7b08761cb43ab874300ee051c24d8497084e140c7b78fd51ee90626073803b04f2375c6ec8f5d109a3cb40f29073045a1cac39687330f1e410c3d39097047a048415b82b506aa18e40c490c69ccb00341e39070801b3b24750803f1dea03ec1e39459001a094417982e129663c5c0c38e651e92038c84e4e65878e516400682f305c252cc78b902104a23bd413187ad210a3cec7968e6504763d72006cec91d4200fc77a80fb078e51647fd8f4901ee)))) (q (q (ReplayFast.packedGroup 6 0x2eb252fca5f06ae0d445ba4a5f97f60d4c5bb4a03940615bc4ef474d8e9a2cbc2b58a5e9b770d641ab8a7e997f18ec5f94c3f893a36ea5c1cc3f16fe18ec5c14c3f8c7e192461f47999dfe1e647f7483f907e4bac65f51a98c7e367a8ced19d05e5469e9949338a33b40dcabc4bcfa67e2b325b2cbcf179a18fc6ab4a878dda2b6a542ca85182a15c45434a858ade15b45424b1d993e15c454e4b0b96ca2bf45768b0b1f362c728a9d0f922a522164428baf0c7e33d28c7c35b1745315e62b835106ae2e5262bcba906a6315a8c5d48907092ece9be8d8b196e30e45ed8f9b19092ec65d88cfb0c7e2eca5d8c6390c8a2ec255dc56f0ada2aea8c4c69d09d945e61ad835915c945d62b78567159d45ce1aa835314ad457e1a88357171d3e6e11c8f9a9e7b00642bd854a9b4f175c8af4be9a80a04d24d5cbe91b4d17064ca85c11355353e6e3855a9a4308e479e4be98c7219145f44d0d9a1a34842b68d4e9a4b34946a985691a2134962b38d24a2df1bb46d7516b81ae03141674b4196a6159c5a0516996ae159c5a24da79b4e18fc5f54b2588c62c928afc4f70d65454e93e8274a2a304ac493514f924e16fc3c4513da006501253bc35706b229da89dc56d156d44e65d1835318a134362b385691a19314e5d2835318a5444e1ad94d09717059c93c47718ee2444c1aa835b171544de01a8021040d32465f683531921438e37790e2a26b24dc2508fcc9a9b15b46a65133a6260c7a0bac4dd02e944c6a6e8206a11b0b6c8464fcd89ae15d47e681070ac144ae8588324a247159c2b68b2ea24303149cb511b89ae1aca2f3c5e71a610dde1bb911a86f30b8c0bf83790695446e1bc80dc92f700844bd50f3a7560bca858c2db061642c40aa4cd7826643ca0e0c5990382158245fccd7117e33d246dc2e311b60d2a889c3590ee143fe964845aa01f0d648074cd7917e18f466b50f586565322803c6ef200d1f9632587e4a1e704ac01b50f1899e0ce210ec179043943be2b485671a1543b613e8046a1d7371c2fe50e98dda367a871c6ed191543860828324a1bf3974a2450d986b2541a304c6092655334e26f8e5e916f041c09a423d916e08f466940a7814e0fe2869c3d10ba143060bd82dd120a034484ec1c72419422e8118d04a0f7080401b50278372409c0ec50338ae646f2811cc130d8233dc80dc6d910be33fc31d93aea00f0d4c98c4c4f8e2a3eda334cffd18163ff43348c4e9ffb31841af8c1283f307e41264ff78d6e43ca7ccd1911f313f469dc8e3c9f83208c41a92889f7f135472f4cd589f204ac48786b29557045c2298036954f2a9c2b8856b19a92a9e5558569154d136e28084db09b23eee1008fa383fa00da7cec5f90bde547a7b2c1b702b13a8606480d903ad118e2318e9d9d42118422f8e9c9d433d942328e9e88c73a847ba84631ecd3d2609894589e6b4ecc4f64f1d84721ca25c6c1bd29c513c62788c4f06ae2e3277dc2ed20e53b2e76094e29d8700a41944eaf8d5a1ac483d4e659c7a0aac9dc40198032399215bc019056d3ab600c8fa29d5700647a44dd78032375a6e3c0191b8d392e00c8e4a8f8300643e04189803206223cac0190f290eb600c83ac8623006418844178032105a304c0190c11243e00c890e9cbf00649f2470380321c0a285c0190a1517f600c85fc9be7006491942498032092254cc0192971005e00c801694e30064aa049d9803250d24e8c01923b1272600c935e931f00644c749c78032525a4e0c019291526ae00c94808b2b00642ca499d80324d524cdc01928a9266600c9470932f0064a19478980321e221b7c01906dd264e00c941c93170064a0b42e980320ba21a6c019069925ae00c896a9313006486f497b8032397a4bbc01924d525d600c8f1c858f00641634967803243024afc01923a1250600c8fd0925b0064803492780323eea48ec0191f7d037600c80dc806f006401b491b80323e72486c837106123c644f937c91df0acc474c359071d23861e88a1a91b706f419148d194e22a641ad8b9a91833f149be48bf8c8e18ec66d48b78ade15b455348b58b661b0c9f348b386165352456c64f202507a62b683d112361a5c34c897103d1228e44d892691330f1445d48858c9218ec5d84481890226ba405d39926fd1c7e413869f0b9919ce36086da89031204416452781360642278c35306a22e6a180c6ed19fd040600c852681a3080406840d588da46a40f940d180323abc8f582431b8d030e0da819503ad019e1cb959880cb0064096941e80c704140aa4029a846055200cc8e100320cbc080895f00324c1418080190a82006429c80d501a2166447080190e1a14e448686171326226406880c300ce018c46892f500ca384c0ec815d0af23adc38381950abe00a438f4301a38e13c418088ac89e30064982891c8603050400c86171382236c032c06700ca202a119c355067104f62158f34816316dc87440698ad6532a02cc3a707a9009e34a869d23c9009632991128033236c8e38019004e13c428185750a8d00664ec8059004e159427889ab0186009400c88ad133a24747d2885910c21ebc40e8531131615dc2bc80b112ee04d4460811d0b4622cc000405991c20cac96f94a513b22384195949b297e009c27889ab0232270481188590f5e3b1c27e898a804f009c02c84f101a2030c221806881a7) (ReplayFast.packedGroup 6 0x26e63768df71372385c69884b91b0526e636086d910c2207469289b91b0245fc1a891c119192b9e198906d0c55284e93485270d821b6442c882514262b8e4d78b8e94271b0436c8861103a4f3c5b08b5113da435c5988b090f0b1614056807b840251d445d807b03fa266a293c6d70662149c57182030f0a284c64f8ae724f20d6436086d910c61f2c95a90932ad149e6326921716392b9e36086d910b21ad41ac95450e1e1bb493c850515cd327e38786ed193e0d5c93cc63f0ce615944804c9f840629fa509cae303b51e1636b83310a4e2b8c10186c10dda2a9493c87710f0a27d4509863f293d1e1636086d910c21d8c2938ae304061e145528c9f24f249f431f86ed0dae0cc43b886c1293e32aa93ecb9b173e01cc08e8164a4f3149c57181db231f193490b4c9f8d821b640ed8aa50c9a21644f58ae522f218fc90b8027162d1dc63b88b1d83fe0b74a2c9333040a22da571c5270dae028c3c2c61b0a4d1a3e1a8835715c5149e36086d706624f7436c88630f961a3c93c918f0a4e331486b87848a4f29dc36086d910b21dd416e94590a0a3fbc029811902ce24e48e5835d256a29dc54e8ba3163a149c64f52799122463a935c3592569463e34781da91231c3c448468fa7ba49a43478b8f8d821b6443187cb26fa463c8e987858f0a2e3a347c89f27ba1b5c9348c67204608040fe83310d1e15e417986af0d561ac46948ecb16ee1534221843d078614b42ab94128d1f1b5c93590230af20bbc0938503040207f432883311a520df4ab78b770a9a0e946698443087a11243838e1d1eae3d647148f5d0d1e3c9401e830924ef08b47a0526f9176266c03d526b8ca24fac16e93d120471b5c2a34c678d821b5c36c88630f96218440e8859104a0cc49578131277642d4836820128b2264c1e283df204655bc44f8c67071541ce0989073216949a69ee8cc4a3ef15ac8bf4f9b949e047456b4d978d821b6443187cb1b5e36dc5f94c699a1e15a46a84027823a15bc013950695732ae45684bb398d2322a5d4c63f0c722ea24f1cc951f362fda3d4d37d0dda1b045d991ef22f618fc8e98b948f271bb45d48bb30c7e45ea3a9cd97080633d238bc74112cd16ee2b789e2842f241463a421582823e9442b87a90e2e21843b1885f06fe20cc36085b7042e29b43a9865d0b7617ac10a90970f26273c0b1872f0076565245ec35906ae29aa331c63f2a75085e2db8663042d114e358845281a322f406848c18b0a23023c7c0eb0f1d37860708de088831a5422051af8d5a49a23a9c6390ea51e569578794a0db4abc8d74fb38af247da168c29105a13b362bb8fb29cb300cc72c4e7f811639fa6adc6b51ab50d061a0906c89b3136476651b18ace46c28bdc5670db5088e13f82228eb718e48bd4309885a0c22254c6ed095111063788440850f11843ad414b850e052a008c1ad002149a61e09580a4cb4d44a5b4e5b8ada396a538d35114e127269a889c881631b0c0585263a9ae52340ab4a93a4c60d6c1a98a92a4c72e4c1aa8a7898cf0d449318ed318fe4e1c633526386a2320c9c3924c98d30d4437e86fb1906329c0f491fd113231a292dc35706a22e4a54dd25b15360d6c5ce525b86ae0d645394dbb9b762a941ad8baca4a7494c5d3835b153d494e1ab835914f14936650835118d1329e6398351194d315691f8c5506aa2a7a925ccc5248f0d446474eaf8d523aba91fc35906a22a4a55ccab911462b0291ac651242d48ce5698359198942761ed81e0982b04d401981072a2242745384a27879e0f3460a8a270282341a8f4c6cf0d5e47a44c952279892332c8e98c92a44b057450851998d5e1aac35883c32332182a89acfcd08b60364908913487fb42f402a83fca4070f3c1e68a26a3f708049404d17a73a15b460d8d17028228b261cc3cf1829079e0f390b4985730e42b38c2aa3e732a4a4f8aa0a3df32a46158d6317a23e6c63a51eba25e0b74a2c812b1f7d47a620c860aa06b40d426e8e5ea3c735442b58ac0a3bb35742b78ad2a3b30bc499785d0a3ab363c2b38d64a3a335742b38d82a38f1ac47668452986b30942b38c3488a70b7c66b845313254716a188388a2e73594a838adaa2bf35140a08a34979f4cfc5e785711a4531461a98af294b745cc52d835b15c52fbe56b835b17dd2a468af8a9106b23142304c33105e607f43044c57a6fa315a656ccad243a32928e0c59d0b0e0342304c7030c11463e9be8d4ca2bf0d441aa8a9ca247170c20983db09c6543259eca330ade2792596d123167a15a4596513b9aca31e46558dfd17a544e626c89268f2b04c43ca950e8b2300cc0ab41758b2205d2688cd3d0ada35a24f1c56d13c50dbe2bb8657090e11f405580a508aa0dbc5384abf957e556489d4ac395862b042b68ab8958715bc2b88d0e95772aec68885711585314e8e5955d070505ce38c91cb02e652d406e417f82fe314c2af86b128ed314e0bf85609723314c1ab8351172143be637856d18cd35368af91389a3f43bc6a68d1e8baf175ca024abfaab22afa53bca77231e2a728ddd17914ba0d5c52b42eb83020baa8dbc35b173146be09890b505e63e1e1f683dd13253bfe098895c984734c42b68d5c98333bfc60c856d184530de61b856718513bfe2b4856718292fee65d8567195505d60ba84dd22ca3e1a5bbc06513260bca5bad43728c6)) (q (ReplayFast.packedGroup 6 0x83c03584d3209d143e37e86fb00de1b0436c8859104a1b5c198850f11364934a2c81190b9a1a7c8f2450f80de1b0436c88590cbe1bec0b188630f96215c404885f0f16209436b8331130a261c6538d631a1e0b74a2c82010566385c0fe806508223e5c463822f046a12ec25684b70ba217341d28d5f0416083c035869f0c124c3c3db850f1a89079e037816303ce4ad486b835d120a324a33fc35d120a438a32fcb4311362cca0f3c06f113e058c36086d910b21bec1a881e71766193689790c08a4f21643d7806f0d3e13bc6b241e78d821b6442c88250dae0cc40f38c6687c3194c1f08e52842b21cc83941f7a2f61a748d84163999601be0378a0700de058c33f865f0dbe218c3e581f71602085415588e91519085653588ef170907de32f86df10c61f2c03781630cfe149c0fb909300de058c33f865f0dae0cc429381f70dbe21843b18859117a1ad453592b52a8a2dec10a8b1d2ad50856471858107de08140ff80190232059430d807316f107de32686df10b222f43768ae10c7e07dc90b82148a4f1b7c43187cb1706149c34782ab0b2223a4545468fa77a2dfa33fc16300de1b5c198865f0dbe218c3e58b010cfe0b34347909311c62e144cb82b3130200845c0861116f201fc0398e208d1f2c0433f86df10c61f2c34793650b220d74482956e8d1f1b7c43187cb170a0acc9be8a5f071d19fe36b867f0f7e2e0a33fc6d70f7e1bb48398b8906ae16448bf8c35184a15b42828c1a8cbf01bc60745918c7e4ef2293d3bd15f5085657a90d914b107de57c91f714b1058e101806f02c505d683694f482c71b7c42c8825135e3102037c6c10db2218c3e5852700de058c3478a1902ea279c1ac92ff13e105d636086d910c61f2c4f7909313f9058e037817502c61a3c36086d910c61f2c0fb82b311d2269c53f41f78d821b6443187cb1b6e2bca0b1c1750c7201bc0fb85270d821b6442c87b10dae0cc434781630ee22c7455280272275058e16686c10db221843b188590dae0cc435a81db0a7608540b182ad210638840398c9c82c72e6c297807302c62e8210ac8cb14ba45e458a865307de07fc4ae8e5319ad05d603781f70a4e1b0436c88630f961b5c198868f02ea164458e90d7042916462c8817500de149c34786c10db2218c3e5885f0f1614ec5b8865f1e7623a232fcaaf14f601cca32459180de076a275c5bd2aad08565739093172905d603785270d1e211436086d910c21d8c3768aa1175247dc65b91f3163e14ec64c80730a5e32c40b1c14102c501be0fb86c10db2218c3e5806f02ea08541018db713fd08560378a1882eb01bc2938a5280df07dc29386c10db2218c3e5885f06fe20cc36b833102ea13ac31c868f059a085415993a10cfe197c208806f0c2236dc47f88e7176d01be31489c3084e112421e84431c423d147a1806f0f6d10461b2838c842b149c3478175127607dc36086d910b21ec436b8331042a18a42a48af311be37f44cb891d162600cc01082dd1cbd08562088535084e07dc0ba84eb0d1e184436086d910be0dfc10a8a6d16cd0856575821515d913ae0ba841103ee149c34784eb0b2216f44f189d505ba2474102914d1cbd164636b85350c5113ae49d81f70dae1ea436b85270c52149c49d81750d1e1b0436c88590f62164449e82cd03ee1bb436b833111f218fc15592511af6110c0a08f431dd613aca6b8ebe91f323e45ea8beb132e050410980350066089c0ab8ee6927b0b3436b833123de2f446a3945905560504a6b8eea8b232bbc6fe937d161d05d6208893b03ee149c36086d910be20cc36b83310d1e0b346678b232742164429a862902ea0ab44a28c9d11cf265c039802100fe38820bac6cf0dae0cc44738997083205d22c8c6d70b221ea630885488b2332bc49e8ba50282265c15685911dd51e4e11c8e1a8d1f080c0fb4411927607dc36086d910c61f2c42f88330dae1e4c10187a908220acc9d08a15071d104649d879303ee080c9be87a90d821b5c198868f2a7a2cb4694899707c2408c2a685bf0c221044585947f089638623d4c52718ae1ea23c9c93b03ee149c36086d910be20cc37686d704064df45d4879313724e844f28cc6942b4df45c889e58c2215324dccb19162e2b94581835322f51e4e6548c570f2524ee0fb86d7066221ce85a92af07c6265a0fbc5270d821b643ff86ed0dae0cc435a89b903ee4f745a8893b1fa6279450a8b3d10e524ee36086d910c61f2c42c86ed1276368c31c8b31167e4364531493b8d821b6442f883310b21ebc3768a9d194a330458d893b023a15bc31c93a109de1b6c6568cbd099a484c8d28a910d9e0b74a2c8181257e1f025a8c9b90a4e284a598c2b311d22b4a58aca5d2a8a2c52573d0d7161d07de9ee92690d821b6443187cb166207dc9258b63056655bc1c441f783ee49a459893dd0d821b6443187cb0dae0cc4a2c8b51024e04b45b182b307120d748e581ed24de24e20fbcb3115ce4f7493489b90d821b6442c87b127462e3ca9e90ef05b20d7c48481f702ce484c68b4b8fa7ba492a5a8c6d70662516408c8ae727ba26e436086d910b21ebc37e8d5d243a4fb46b94b31a7ba149c6d14ae78a4e2b8e36b8ae6942714eca7a49b983b6149c36b862b24d21b0436c8859104a2b8c36b852715ce284c934833127ba26e46948b0991760f6c1f481fd16ed) (q (ReplayFast.packedGroup 6 0x7fc1018227163a09340ea8747004a17a405888f9159610d45a740b18cfe05040588a8114d64324690467f91fe432477c45e98dda208451f85bb0bd219fa410c6b913be280441089f28bd3133c35c86ed0d8e0b6452685b70cba17a2316c32f0ee2498c389862d0c1e420c51c89191f52467416e890492330fd4471939d144e38ac0398af502822cea482ca3924c624146358d4317922cec486c2ad090124164828141185d24167048073169118b6312890504062c7451c8d4b028218b2482c66d22063be247fce73023a4af247ccaf7151223e460b443580e610d470982131a3102c67398803106602c460e8afd11f301cc21a467f941219fc50748f78ade04743b248e78d7218e437685b5079e4c44820856f05b22782471c3f51dde382403986708c5b309c5ff8b7d01622434316415f9a0635a40af8ac7147a15bc08e8b4d00e6238c3b28d7091c70cbc0ff8203163a2f541268c7b03aa08e43a38e1a8ecb0f3c936899082bf2b743b88d6914a639cc08e88070eca057c0b2814100e62bfa46fce73023a4b122d0c6570b41235e25a8d3a91974c1c2148e2a917b036c83b41c7838e40e47c545e9880617a23a9d513062908d666582350ea51eae17980531f8d143e3018324846b36c46d78adb0c2e14e42a0853f0c3a3594386832f046a143c1d180f703b206d438c88cb1af2133c42b8c928a1f3594287877106ba36a445e87ab1197047452848bd865e0b74a2c8053026a042c80186e10d6521f60a087b08f5721f46cf87ab192521f66188c05099e215a3d5c8570cd6133c3d5896d1695215e2b786ef06aa235a410c4b70796246240dc42b1e3d1d862318cda8ea7332c0b08db0886b15bc25b843482c336bc67f832f0e1a1d4c29981610ec252fca6e82db0d9a13e409584fd1fae1c1c2ed913104d61894910862f103626923f0c1411dcd1d863b086e10ea60cbc3f08625104244bc16e945904023352410c1611b1e1d4c197853302c2206e25e828f001a468c49b47e18ec21b8443587528ec31b84197870d0ea614cc93181610c1e1f84101881b0ec2159488c8bce903718dc8b68bc08fc30b74a2c85d50f6f13e4359476195260a3c7f390830f6e108c6ed8dc51ba636e42838a3b00e62d2a3a9c161065e143c3a98a351aa233945a184bd0b46206c3b09335023200323a9c1610e1a0cbc3a9820319fe1ae42878b1d15261edc31b901317811ede1f9887d1b1d1d4e3a98cfe8e3f190435c835b10f61c7c19c475382c21c3419787530f6e35fc5af8a4515a212f4039811d28de20840b247b7879e3c041fa8f67097a12dc69147538d72143c8ce8be105ba2a4c1f9875310fa35fa3a9c6b910a620a41e785cb0d3e4a5a0b0c5370a7a1dc43a98c47149e358c56b8d7719f63e6c2b784cf028213bc403876502c201cc5b447b19df23bd433d8eea8ea70cbc29b853d0ee2498c3d887b70ea6343c6148ce522be12dc77a467f896e19fa3a9c7b10a6e1edc29e8ac30fc21d4c422c70d101316b49ab47539a5635bc67a8753096e0f2c83e47e18b9218923dbc57d0c4a194c8de47b1865e14dc29e877124c61ec451a8c2919ca457c5a18073210638223d8c60f0a7a1ec45618dff0f6e29146958cf515a22d7c25b807308691ede29e87b115864c24307853d07ea14dc9fd87b71a3612dc67447b7a7363fd23d8c57d065e183c29e870d0b5607347e287a9a33a1ac48d5855c8ee30cbca5f82db0d9a55ec00f810b020a423419286b30d1f17cc9bd44358796047421a87e109e919fe1e5840320f9198e53a85711771197e552856f195505d626b817507661582317d231121e27620adc15b12b91826617856f1519149e15584808a1f478c2b3856f1599134e634856d0ace348a253c095012223da229c0a30e2910467178e350c5e386a1c4c56918c5083e1f7895c84171bb433141f79ca6249a0f3c45305e505d626b943b126d058e9be8c6c80f718f49df406f80de31240378a510d821b6443187cb00de01ec0ba925302c607dc1af820b03ce424c5c9420b80de1b0436c88630f9601ec0ba925302c607dc1ae86d70662082c10792791b2d083e03d81da84171b5c19894592396014c49c41f7a4d60e2453282ab14f105d603d816302ea01bc91f922683cf435c586417582c601ec360806f0dae0cc489782dd28b2080c1008175026a041c38c835d24d6079c55c417580f6080c0ba8a1303b5079e2bb8c1482eb194490b81da80f701bc0b1807b02ea079c36086d910c61f2c84990d71725079e92d91d3161905d69be807b840601bc0b186d70662079c03d8175041635940fb820f046b19046cf420f80de079c6d741f796da1b04056865703ee1b6443187cb041e08d46d782b3238908d60568657225e08040fe8b77213a53d2107c6c11b160acc851420b8d821b6443187cb1bfe082c5af8d2b1aae366c2b682b30ce619fc1c4420b8d821b6442c8d65113634e20bac1e715c501ee0f3806f02c61b0436c86d706620d440ba820b0b0a02b4107807b1915083e36b833100de083c056865706a21bf437d8859104a47f41e281e11766516408c85270b99083e056858500f6329a105c6d7066201bc36086d903ce1bec0ba816306a21bf443187cb10be1e2c2878b5f136626c46958d57136a366c64582b31c2e516420884bb095a07f408c8065094e08d48f283a50416) (ReplayFast.packedGroup 6 0x28044f18a1f0f6e0cbc0588a0985da08140ff8a090c51287e19780a293c7278c197862a93c7280450f89e30e2236d49eb4a1f94020cbc05888a703a61532453c4d5114d28061cd8a009433291c1e78a3694070d6c04d942c940302c43db82ed143228042ed81ff040a0cbc0128a090c5224647f38a029433280450ac32f0c56281638888ac940328142ed903314012816197862b0c4e0bb43db80b1140a02c41768a01065e189c50986cf065640dc88884dd2afd271650a89c5085610bc7c14a159f0238dc2168f7e942717c4ab64a0f83fe28262de89e094030cbc48c8fe714021532502c1fd040243342f789e094030bb419780b1140217542ed95570c52280e33b8902940302c426a82f105da0cbc313862b0d9e28049ec91fb0a0128063829147120527ce5038213149927868a68cd3006d0f261e48ed108563b52490c499091e391a40dc42f085a3d4209cc1391c051d4e217881a8d8f00cc1fd41e783ce12d425e8b3483cf2d5c25b8b2e816302c4363832f0ea6248495781e721691d4e05881d301621b1c19789e10a8a42d443984f722861b844da8e630b061c34197813105e61c1c85a8057255e1db4357887320e6189413887530745279e0d09218920b0caca6f890493cb340466e84b919dd2786363861913c202c4363892113c60cbc95781e707fe4f5a4f1c5830b0a0fd24f0c0b10d8e0cbc85a892183a61512363c0b103a6152a11ac619014502c611a87b7065e02c417889210d8d277e7e183f8924307fc2ee82051e791b1e36380b10bc602c436389df0e2224824efc0b1046a0bc44ae414182822d3a4eaca23143612e450f49c59c7210a471d46c7846a0cbc36380b0846b401411a49b580ae025c1d9815e908b06f418f47718ee2290c25b8a2a8bd303dc8bb43d38d06559a1b9c9b51c2508d611a89c5118a0f4c05883730e26211402b85e912433f0c9eb484587a60dcc11a80b10af62484177812b138a231429e8845231e422a422c71309f214f42bd8901134a189c2fd83de8e3b382c422871c938b02c41e983730af61c4c48080b106e614f411a94df120a189a462d12f118924a6391928b07450f4e05883730af61d941e9471d8e3a383233fc05707f10dce2a58373046a186405886e110d517a60ff83e302bd0dce2a58373016108d605885e9246a08d42dd45e9846a080c3128305858a194411581b9289e07620afc99302bd08d610081fd016208d418289290ca208ac48d92170372194448c8fe712ce09d44818341228d0c1610180b107a608d418285e90cae1c040588201040653a40fe801b123617f44a283f9076207e42a5867f23d91dc625a84bd145d17a605892150bd10c1611a820301621dc43828305037227141e980b09243248428049c5840207f40ec80c103f2136c48d82ef0d661b242a547718162485411a85e983fa02c42a5870d0d920e8c48c8fe70372259c13a85e9289908d6162820329ea0e1c3b88234916f22dc1a743158e1a47b418a9089074526e61ef846319bd26d6794842d1e590bfe72082ff1c9126ce61c8c1a936301541fd47a9a8b20e12058c0b10a92151419786190b5a07342d587a90e2236d2002cfe71d5a001422d8562934f09a41a749a580a63f5c35987c10b7e081a4c8c42f1e59254e2ee895288232644116841093233ce47a38f4a930f24a400b90cc89833d7c77b82fb1e5d04f609e84c092db0d6c56d41618bb640ca058c0b102c215224a9d3d507f525163d6884d074524f60198021026924ee2fd87449233031c06b81d8920b0b6c368832106ea0b6c368912a91ff03dc47cc1d901ae0b3a47bd1911fba1d12473c29f2315232e7fc89ae827b04f4217842d1e6504f609e8f3690ff00ec01c800090b737ac6f884291bd9215e71184291c492116217842b1e09208681383a28f6f0cac897885a8ee302c41b986c68ecb1c4c9ab46c78a961c4c2bd89c50e0d0f7e43f88cb12a638c20f3c4ff07be079a1b9c53d06e519fe8d6948903b118b62838f7286e70cbc386862d065e0dcc36485e90c1e21ac81394bf29ba0b6c1ba897b21620c940fe84f902563e747ee841d086b17cc18a43738e1a0cbc1b983a301ee076406b85bb059d0dce197843506e6409a316c3a3051e03dc0ec81b5126d17a689782dd28b207e43db45c383fa404466b45bb8406189221ad45909fa48642ed862486e70cbc16d86cd06e60dd4941912a84671abc1e141f98d5e170c2e2815f99ae0bca058c5450a9202c46758713065e02c4119860f19ce133c0af82dd086a46720afc77102be02c467384cf144a18e40fc8a8317fa047442b41f98e260cbc3b89263016208cc30786c92106339c2678a25028238240fc84359f52337c72d8cf683f3016c19787710b36467435882e103aa07342d685ab03f252cc90c8ef51dee3ba47708659091e03a40d6808d08ba13143f9881f04ee09e41c282cf25864aa2119c8450c49089e0a08c4481630cbc058860f044e0b74a2c919d00a604d4083834f04d640ca113c32f0ee2057c31680b10c1e089c93182331ae623dc5654233a10618e438986ed099e10d47d488e302822a149888c0304662a2a21ad19d0d620b842d685ab29661572113c713044e0b74a2c919d02323ea42dd87651491089e51f84cf044e28145019310844f133c36388e7149102c60af862d065e1dc4931866d0c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c43158005003e1c347dc853307ea005c897929d03ce224c2f080c10196033c066898f012200bc1cb807083cf025c0488463129101c61fa850307be235428b807083ab284c1ef4017800a02c43158533003e1c347dc83f50f6e1b2c0b180350066008426f8625121e106418a947f094607240e78017138e0e8a0b1c1fd04022dda00fc005003e058c2ed85792431058e00287b7003e21cc2a6401f842e1edc00f8711074602c4462800503924df41c2829b039e22f400b896b02c614cc9d8861307ea079c8d09137009e07520f3c7b70e220e8c4628005039e02c49be88bd002e14cc1fa861303920e1414d896b033e44dc0eac41f07be079a0b1c7b7000a41cc2a6401f800a4df400287b7003e0bcc0968131024e085c46280b10c561c3436583a322b206840cf921902c61f0431289450a26239c5044163a57e11fc32c401f83aa0b7c16e86af0d560b5c3588217118a00143db80b10c56189438683a30392073c481835d29ee213445e801723d20c54010812d00ae1004027801f0f8a079c0b18ced19ea338462f81fb175d079e22d8b2508221d820b1c5850c66059c67f89af104641e45db833d18c1007e00f81630a1e368a0b1c163097a0bf440c8a3882c72f840b185d110561f8c4028431096610ca0b1c3cf1432358c5a28c7517a201cc3c9401f9b0617a45f0801f08fe112c0f38d55079e17440b18823105620d43f18431086619ec9f985ee83cf354c6c58bdb0472441a00fc01f0ba24ed40f34217842e0014388868d25d9085e46287ad000a1edc058821705e6049c096820703e255b431282c11411085e3d6800501621ac435782c3042e145c9fe42178f5a1abc16e82ef03aa3bec161844b08020a8c00287b7016218ac28f857924320e5c10b8cf7176e33fc2408c608d1710ec77642178c6e085c0b18da31b0612f400641638ba220ac3f18805086210cc25984bd02c617bc88385e904722f7a2f4c5e9160d17be5aa8073148112ce6c98d690ace13d42598a52842f085c6d18d830a1f12f417e8a48842f0f3c0b18217097a0bf451a89f90902282a10bcd63042e12045e8416382c62f2c2408d50867b0d4c19e41e7886210cc3b8807303cd0b0e002862b0c4a47b4160c1cf22ed075600287b720e5007e1e683cf1a11001600287b70162007ca5f94dd0da60b6c297957b0f561384abf82c30f45007e00287130f6e02c429b801f05820e8c0ea850f0d1619444c385ef11791a2e00287130f6e0b041d180b10a5e467414e92128583001400f87130f6e02c416288c5039a24b429782c10a1f15cc48042c1920614dc8ce86b10d5655fc20d8626803f0014058853712c6001438987b7016214dc46282c1074607540e68903003e516417986b10d561abcabf8945117a005c2878713117a251489b841f03aa14dc45e80172a4d0b06462801f0f6e0bcc35786ab0d62001405887ad0a6e03dc0e682cf12060a4cabf82c10a1f08148f486288583549c4f1401f80a60bbc46280050162007c50785370c51007e29b862a800b1edc05882c10d9614cc00294bf29ba0b6c00f8be90f5652143478324800b0b04002850f0e1a22b22a7c05712a5143e3db82c10e1a1a2c05882030a9e553c48e86cb0baa143c359468b8c4a153e3db80b105821c340028f010a9d17a662e8a0d18fe39bc636454f8c1e1c34299919d0a1f0b7447f882089d742143b78a948823104495942c18a9a001416085810d1618a2160c5810d1602c4160862a8593195c48542c1919a0bbc27540058f6e02c400294bf29ba0b6c36982c10e1a14cc5f487ab064a17cc49442c385b62fa43d5850e85830b0431480b1000a0b042a682db10d9001616087b701620b2436585330586144c28b80050c4a482c10285d517d21acca2c82e12966158a002c0b10e1a145c28985330c1e284c20c83f505ba246481383a320e223fc07b82710009052e77a8f5d05f63cb2038c54f00e21dc403988e31c52384c17d85e880e33dec7bc8ef51c623d74796849d00e2052a2f4ce2b1bd238c423289b28a9f19c40f393fa85870b2438680b10f6e14cc16082c307463f9c48c81b912ce0e14a2c80531fe604d4019845b13710b0e386894501621b2c299854f04060af4161827104020fd431284dd0bd2169c29645e9a53a1eac8cc89928a9f02c4365929b0bd21894102891d0baa176c2ee86b324320b844c9947f0a9e444429645e98e1a251436585330c1e467435785e90c15278e9a79137083d21b6275862a8593153416082c90c5617744ae42c985de0b044b1812b026602c416088c51f7e18a2160c7b701620b2436585330c260b0416d957b0f5613843d142c185921edc05886cb0c32184c299886d058a467446286b11fce44dc160892d083e2802436c7b70592184c05889190c3214cc4368305233921b63db8711074606e443642c98162278c16282c929ba153436982db09aa3af47eb914094131b3c487860a859315347f382c8940306dc4bb852c8593278c16282c10592231406e81b512ee24da4f1c7110f6e0e8c0dc80b103b203042a684d513c652fca6e82db0da63af47eb812b09fa07e44e885c71b6a44da4f1c7b70e220e8c81387b70e2202c42a6945900a613f48f589010c4d240e88b91268bdf516402980b11206189c2f786cf23d62fa23dbc9e31402161434587b7065e02c45048a1513c7) (ReplayFast.packedGroup 6 0x6429883c5186624c436c8859104a0ae48ec41e982b61b7c42c8825135e07a215cc6471a7901c603481d300d2056c2e4807105f21b7c2da8859104a17441e28eff03d1056e034815b1f720e7c1d0891303fa080404a8b77006649ba0adc06903a601a436b8005057204c4298815a85731b7c42c806926fa08c415c836f06722e221b7c825135e401c64943398d824f3c5f942b98ace47542c88bde846320944d78d6483d307a469c413b8c9207ea03dc9af243e310a034c06f000a01a434c86c118662a342988609185e1b7c42c87af09de047450340698db2216441289af00f601a432b8005027616041f28531290e136c08c8c4914a2273c6bc413b8db2217c4198859027601a4002807b16da2b6c6248d6523aa08c46d786410cd647f464983c501cd08c6866865b0c2a22046d4413b80f6443c034c13b04624f3c03442318d2e1a543608b89187a2a3451386490ad607ea034c13b046225b456d8d8f00d236ba118ca0500f5087e32492948277001409d86ed0c7614ec9e786990d822a345138c2f0672281a09dc00517e62b6c9a0864906b61104a4f8a2a81cf44bc002865709860dba03dc06f00f6039c37d8a2e81cf04ec51c86410c7600141c3888704a201ec59c8c2114021b0430a86d91a66217c10985b30f1620cc2f5822f046217b413f80e70936199c10f82b8910f01ec09d8887153628fa443c07b145a28cc44385c900e204ec51c4a2d80f604ec5168a3faaea28e2516c6fb25c228b203dc07b00dd28e69919294946f36ec94a43058c2a0c12504c35b03f501ee09d807b141228dc34b85b50db2238c6d74a09987a28246c74a378c8e0be251ac81529b125b64b68bf280f701ec519c615000901ee32392e126ba01ec6d44a2f98421b047d885b51a7104ee09d8c210d824f3c69c4a2d977e0d6c55b4887957a0d6c5e3413b80de221c36080050c8e04ec36c85b510b220942e883d1145714ec6b24887800a14ec4434a27951a0d6c5c44a2386b22aca279c3d109e5288604d88a0943f15c494a43cb945a28cc1e58a2088c7480c23146638cc615b42b78a7282eb15d40ba4a0b8386282a50ec4a3235d28663588eaa89b313645554a158da23e7248bc643122d283e1ac9094910715bc44148b58d6e22d2506c28b187d282e85894d480cf0a440334a098b6a4cb20f4cd8f03d23592500c6470c8234f24fdc35317cd0a5e4fd82972ae50b4e07b82d293b3404426b89d893f3266c6a749e593a2446a4f1c14f0f4527560728eba92a71ad44a988590db21a549b449538f5e254a393c0db0e4d26e63569030936706dc18f49a586da51320e2c1c5126d264e2b492069207059c481498f842635824c3c6ef1625256663e8669080655c24aacf591eba10b47144953a31220f22e0c9950b7e170246ac8d51711228e387942a910f2a346178a07110e1a5c451494f929e46dc54b494f86a60d5453f48e7836237ea176c2ed10d51e9e47387a68b8f00b401785c68f8b29c41ed87c492930d6481f48e797ea33345fa88e684b70ab412d48218c8a2082494cfc1135d24767eb919a8c6718cc9b641158af205e408a43eda55e04c426d83ed07ba3e8a481c2d906a654a2439c53b00090bb6439879505da369a472d2711a6d215e42b88e516c123fe5308355160d239e1568baa91cb190c81248e390c220744f648e18b6a16dc5ae48d59f4a4b949d0486d899e396a42ec20103fa057a42bc647204921165eb809b1a39208615688c6903704cc7df481995b215ac6c647618ec22a8c1aa8c588fc7389c40d88568f8b195c7298a708f6f29f42b58bdc8f5b371c22b91b9033623923d4d2f91a091e4e5f88fd917c91dc64ae84430a951d861ac835115291d763b889d48e4321141a5468f8c9229ca339c5b30bd519668ba8ac48bdf159c63f45e9990a159c63a450f8ada31b2208ccc915b2104484a8d8c86e3191c3248b9c846b08d45d5823506e113a632784df87ca3bf225ec0ad07b62aa2259cd1d0ada352222dc4ff08b51046664835915b105f62198410822f05f408b4463943a2384510445b927a26c2219c35306ae3162218c0db23ad106626f92e888232e5c1a88baa867b0e142b3937523a908ce3588232842f085c19e8da08803214c3ae9297105213a21cecc8919760d7c61e43859ad2440c6b2437186b229f218ac3150c8e19245dc433d8c82191c69d4315979a192c68542c38ce63102160cd2713c90a5e3249576846b0d6c1ab8aa2842f190c3208d2e83f71adc39041d59d9a15dc4b48036819b4dac2ae40b190aa2172038c0710c8a190c3208bbc80e301c45f1864b1a5901c632386491785005e1b88718800b401400281d3000a02c411a8005002e52fc05880710e2206846da40b1802e52fc08c80b10da600143db94c905b65374066820322b207ec04b93ff0c4a07544a48955129e395c4ac41d585b607520fdc01705b602c400287b7019a080c0b193c50c4903360028017297e02c436987b7299203342a6870d073a176c0f3c1a12955033600b8071a9ba554400b94dd05b602c436980050f6e52fc09389a521f6007e35694190649005e00281d3000a1edc00f80710406005a038c7111b6a0b1411581a103464ac40e482970f51005e00f80050f6e02c431585330e1a3ee41fa8017012a0244897889303ce01c495883df232e0bbc50940718f6e)) (q (ReplayFast.packedGroup 6 0x24348e843898d9a0b6c19683c71e710cf6644856718f10cee32c820d0f7e17b4128937d00da17e48ea833b17f647442b382ab0c110cee03685ed17f6322429391d0841b344c32786590e123eda036cd130676083403686d10aca25a432c85ed04a20cac16d90210e0626544d2433b86760832036c06d00e208348e8833b8c220012106c5f90676083403686d70c450cee8b18658841b159408d90290aca046c19e806d0bda385455141158ffe1b7a036c8b5071217b42b2820d000a2cb430b8d0d022a046c69284d3055a01b208ac32f000a185c6868ad10cb217b412881150392055459686f30dee347c56c85b31c7a306470e882305b21b14109871b067617bc2b684cf1a2917be19d8a310fc2350219dc5670ad254dc3f08d06841b159490c8653065e2b641c485650cb2486432993b10bda001430b820d15fa2c3461b8b0716160ab47e8420d8cb2001430b8e1d0aca48643298ad124c64ec42f686f90dfa08e41068aed185616d416c866d067a3be4854833a841b17b411c80050c2e2b442b286592432194c37986f70bde2bbc5a088e105b2197410686c51ffe20ec3528167099a07244f745ef8bda24342b292190ca647421c4c6590bda09442b28b0f24320e249be93b10ca617a457f85ef000a2b64581861715f626bc411882f27422c121c4c6590bda09449be8388961f17b4128865926fa2bd2586cd7f0ace355a585cb550ace2d0a583cd850ace357a582cc710ace3202581cb070ace2c1257fc6590bda09449be8c730ace320a57ecd630ace362a57dcbff0ace3002498c93107452be622b80648bdf17bc6374af78c2e00122f6cd130cb217b410080ad28d207f432c926f0bd92bd663b8567190d2bbe57a856715f1143e617856718790e261c4850f18c90e262b38388946354dc5184aed9ab2159c6c0489d8d9a0cb444e89ce824b044409247bb85d21eea4c5c98b1fd12b9e322924f27223eb24d3c5830262136a0bbc2dd02ee269ca3a4ae58d721bfa571cdcf2a4502a632b80a924dd2b861b6922115c21b4ca5f832b251e44ca570d22105c60db4195928f06412b6619686cd000a2b4430b89ce95a314e4002462d9efa18b477c4acb8c72190c66d4ac585ba314a520c2dd14812af62ee83f4957313dc1fd4ab78ad6168a557c08d22e12aae8d48be69553001403744678dfa119a551c64527092a869d68a591e9126de67589b719f233dc67f8d050b664f4a54ec32d14b12a6e216887e952f3794745842d1d1d1af636c86bd19f1252e07d894a90ff21fc03b414d9cda0bec7404117829a045a54ac0050661044e3598fd702262a62549c60d0c36482a548c51f02ad2a2e1ab931a948f056c36885c910d604c40ad82db255e07f4523820112360f1435985b1151513868b384e0951b4df41254a8b9f5e1b7a504c5b30c922822544d37d28b52a1635c92e695030fac3ca4a7d86fa1a2a53dc9fd27d22362124c01b29d2450c1244a75809e09cc1034a178bee499a20cd405124e0bbc20c49fd8916117c43a478788521e1a009c7550faa141c24c8013095d18ce139863293eb285c4fe89f494e34b24ace91150ce927f615982ab13f929ae53582b3055a2e7a535cbd1055632a2532c0c326f1285e15682ab142d298e13882cc94c315ac8c34a5f8e821e6252ec0db219d2966002914a94a700140ed449b89360692523c58309b52916a3580d705a5290e3858fa88d8f00743634a4186920a446294a3f818a46aa129c0dd21fa06e4129497392e642624f7c57901992206354888093d73ca424c8f2e8b7f408402981ff0b7e1e2213ad1e1213209d23f2cc9b0fca33724f4c9ef13d20abc4f547e595622ed415587e4844b1b3416d902103fe08924dcc6cd139d1a9e35389b894734a3c9bd834885ff0bfc72645bf8d5a16fc4f1c6d31316278c01b42ff85fe10b42178f84893706d4a3543c98da60f22173c2e7093528be32292992709120e4cd8482945b0f147fb441783d6105a515ca2b145a47d45b54a2d96420d64533481b8256206a2f5c6d10bd5079e36994bf05b60c845168a2f0ca2079a517d4dd040e44dc0f88998945b0b6c3698325000a14c43d54a2b96b215ac5334a2796b2159c5a34a07a1ba0e8a500c6ef1731273e16d89cf204207f411244018d6e10024e7c2db206e26cea24872325060c8c06b8154934b0b6c810812d024e43eca244225844a4dec4ced0e1289108961918321044a018a4b8c9b311ad25b628a915487930b9ca104139879204e2498c27503da269246bd40926b522d66ca85671ad5221e0de80cc91031ab435890de838b06f40e2866a906704bc4ce45cb899e22d2200c4010d361a744b885ca8f5334fc1e88d6a8cd715d433542c18582364446b8d008d83160423e46998f5236b2335c4d70199199e6ca85691a7d182663c84811ac917e6a398b5a8bdb2f7c2b38bd28bd74b5c082944889c30b8c317449b89c2415a048c095012209d221ac045090d042e36882db2af61eac08592d7064617e42ff8434882f5054945869086df02ac1f48aa886731b4c16d81fd204224f43d5841705731c8c19241e981ae036433b415b80e201ba054c58501524392038c06903a601c4002806903d241b42c1853118661b6442c882522c626bc69c864709ae4762038c06903a6056c038820103fa001403481e920da4abc2c181311236) (q (ReplayFast.packedGroup 6 0x140c2d98135262621a40ca8ee710623c2c0d482230ce5044e75b805b006603e408281071dce3c2c0d482231e62256c79483a7091a102402c8fa107ae1b0c2dc867310d220c206fc11902ba3b9c06f8f29087a42cc28f8ed7006604447ef842081bf06dc7d0850320420562024c04901bd03ce76b8ee681e312442478f3113823cba06fc00f1f95030687b8e80817f003c3a340bb82da3c8204ec089048e54241288f31013a0a2c82e400f817602fc78580ef1d02061c75b805301e202ec05f8f0b01de3a040c38eb7001e24dc0c286af0d562fa205fc0f10176061451f40bb9e5a003c797848f01e2044c06f80ef1d02022407980f71c263c8c02d803901760aa4794825721663b9c05f94f91e16030414e809d1e4a43b439b40bf8072016c044876b20b61cbc39e80bf1cce0a9404e429d81ee3c8c0798e1301e2044c14e80c1032a219c0ae8eb684af003c1548f291e5e03c40d681b103663c2c7738f25062e48aa05dc0f701e603bc740800f1e5e095c05d8609068a3ca41868f2a84af037c7968113001e3cbc24780ef1d0203cc70980f71e460cf40f78f2701e2162c28182571dce043c76b433d8072204440788130e5e1ce43fc8e67013a0ab42654257801e3cbc06485030a0e3c6c79441ef88ca4f047a641cf888a41d2007c00f01923bca060c0f10d5e1aac35880c704a20954060400f81e6140c0078f271e5a384c28b8f291f421f5c39c803d074e0c2406480c5018e259c74084650a1d003e796800f092212342f48f3081830d1c790400f8a0603c4796800f0a2e146c7948ee701823f24709903d1fc616ac6fa8f0b053a0d0c0e7947881833f2407880c5018e384c0ae8eb70212015427f8135039e0b7416d837a801f3c9406080c9018e25dc791827d01de3a040798e1300b6022428180f10226037c28b851b1e523b9c0d7800f0e9605743ef8eb7295a07bc0848a991e5503c684180ef1d02102c79480f1022603240608e13067a095c793844d1e563bcc28190a684af030406480c712ee3c8c796848d0072161c08980df1b920e9c12b8e670a1e1cec39f87d90fa61fec7d0807907ae3eac26386c30ce6486c930450f8182032406389771e463cb406f884f055a1e1c3fb87d91de613662818fa084af00e439687350e721f443fd884f013e0f5c26384c504ae2982226c3b30886015c2ee93030f7a2ae41fc8ef30aae146c28884d8867b03bc7408f2d08ba1184232833d1e55102e07880c90a2e10f449d922881e3032407882a91e5210f41a08a1708463abc7ef4341887a14742898f988553031406380c91e5a3cbc4b38e8106823cac154845d08ca0cf679383b30bba110c33f42a9818a031c06489671d0203dc791833d018a031c0648f2d12ce3a040798e130072016c07b8f23091e044c06f884f0e761cfc3ec872f0ff6399c263867905523f842c48fa108163c9c2f085dd088618921a0cf2d01ee3c8c06280c70192259c74080f31c26123c1d5846106823fec1e3c7370f9a11321a0c0c7067b094412a91c91e4103c67968f2f091e044c0788f2901de3a0407980f71c263c8c01c830d1e5611841a289d5054a41aa186c0f31c2603dc791830d1e5a123c08980df067a13143fa87390a1e213a19ecf2d01921174232934b1e4d0c36798865901120184796848f0226037c06282a304fe1e3c3fa87f30e72207c02382b501e606c47928f0b1c260d1477380391e5604341e3846502a606f4793831b09ba3f5c54c427980a209a44a840f19e5e0d042fc8f2b07720cf474080f11e4609fc13c8f311e420c340528298867b3cbc796848f067a1cfc3fd86a50cb10cf67978341067a17e47958f2d091e19641dc811304fe1a9479887f7061a1cbc22e8e67054a213a2fccf2d091e19943fa87e70cb23cb413f8f3111b217e2332c1131e5a037c262846108be3a0479380f11e4609fc33243418c120d02352c1131e5a037c265878f0cf23cc42fb959c8c133cb4797848f0226037c06480890c123b9c02e81b1103e1d2c3f98817098a1194793858b0a063c6a304cf2d1e5e123c06f80c9018e030407995b31c263c8c02d8609056a3b3c785466581023cc2304c1131e5a037c3f984c50f1e119479885f981023c9a1a2ce130072016c79180891e5a123c08980df018e11844ea84c504a209543f98f21056a011c1258f0b068a3c9219ec0f31c25044e2f780c9022617dc841833c822717bc06486090bf23c9c8c283b11e36411c2f08a130bf6147c2898ee70226196607b8f228227044c1a0c0ef1d01044e7968f310cf609fc797805d0922037c06480892582283440a8f250cca0d04959811324f517e62fc8f2c8c133cb42f787251e4e17e621790831c2517be2138f2d06e63ca421494671e4d17b649c8f208bd30204794450f84a20954269c2991e410f1e050809f04aa06149398f208713146c773433d9c263cb41b9842f230a3c9a19dc84d28f61c8a106c48d01d213143fb87d90e5e572a036c389078e17b48ea8239067a0cec39482ab00da08348b4406d86760bd4036806f144d0f1e19e86590bda09449be833b05ea01b40378d130bd24ec457a433d8cb217b4128937d067a0cec2f68389055e1ca411c91d4871301b45fd433b8a1e0cec03685ed04a219649be8bfb0bf2475419e85ed05561964689825126fa01b4166823907121c5410890290bda) (ReplayFast.packedGroup 6 0x2de978872c813b00440078a1b0a961d742328e81009a0ffc05940478b1a3a02008cf2d0022011c87b8e12808f011c04e800f23b6011c04e8011037206dc05d8ee703b605743dc8f5b1d6d011e007809d016e02ec02381d68177004487b81b71dce0044709815d0b5e3adc2c68fa92059011e05b859b013a011c794848d0022003c0e680bb1c260dcc07480ed205a4aec97b8eb708ba0074028815d098a3c9c77387f7074e05543ec8503080d03b600880b70e2609ca05dc0ed0b421df205bc01121ee011c794800f013a07640db8ee703763cbc28381b51e16022c0dc8f25034e3f9c0ed8919091a01840088e1306e603a40ae8eb70b1a40b47ad845d04563c8c111827d1e6241bc33a87d9016d02760238f29091a0184008800f030a067c0cb81a31d6e3c2c07e809d1c260dcc0ae8ee7036e02ec0ef811103923c9c1d3824b04ce101c2818159110225c4280854684cf1f5c131c76902d5092e0d194ab0732282c2908515009e176c139913e822306dc0d68f2f215e146c08888868393384c07481c929563c9482882791e41072600790b6817700440d1800f0b5e1c1c05d90b71e4d02ee04e8e130b5e166c05d8a7b1e5502ee00881a30e0e067c0cb84770c65027687b8010808f004487b8011001e384c023809d1d6e16340cf902d0cae10f405d84750e0e16bc52940bba05a067c2c6910d20e2219204ece1302ba3b9c0db851f087a06f40ac88811faa456c2528562808f00440238eb702ba3b9c0db851f216610dc0ac88811fbe4fd2023c3b1205a10dc27f8203136100460238f27013a3b9c00880cb01b20724709815d1d6e015427f80bb076210dc78d89b11fca107c28985bd0a1502ee0238f27013a07247738011036a06ec79780d91d023ca41b9850701763cac1d9844324f633aa0e4c04702273c9c061c00f088d02ee23090a68023011c7938113013a3b9c02e8e8101ca003c7e48e1302ba3adc02a80671e4a02ec0eb946b018606140d085ab0b5e3c2c3838f2f01fe123c00890511e563c841d9828d04ce0d3412540bb808e3c9c089809d1dce3f24709815d1d6e13fc02a80bb0b5a074c8c681350bbe09c481b40bb82260e8404e8ee7001e011c7938fc91c26057475b80671e4a06bc02e8e8101ca07640c2819524463c2c07f80bb1e5e123c8288f21051a099c54640bb81ca022400787251e5212348288f21051a0adc1888f311e560a2c82e9244813b044c0238f271d02003c0db809d262605640aa81bd1d6e0bd4018810f1e16061c0e482630a92152c2bd828306363c9405d828d2bbd0a0ea018397034a075a131c1b702aa00cc00e81590dc2235c72e8f930ba614f41fd41c9808e03c62218f26813b147c74081b70392044c0a9802b01e203947948061036e1e0c75b803f1d823c2c0c3815301f200cc00e803104c63c940d590511e420a341a6809c84c706dc0a9802b072e10c44ba42578526128c87e41c99d02011c79381130392095c0c28eb7007e140c00784470a3e3ca41b995331e56025c1d9806700ae262a12bc1b7001e52fc0eb41c98792140c0db8113008e3c9c740800f088e095c0e48095012e3c847958263030a075c1cb82db1095098e709803901ca491491d873b1e621f640408f2906e652b212bc3b5076e51020e4c05500ce262a089c00f008e3c9c22381c91dce06dc089842706e60ec4859851f08420564123c8811fbd044e1238113008e3c9c12b8f2b012e0ecc02b85dd02c6468212bc113030a3a0400780471e4e111c70980391e460394230848b248a037c39d86790cf61f6479884430bba02043128f290bc24312123c1c91dce044c0c28e81001e011c79384471c2600e4989810500aa140c290851f0a2a3f5c7948373133654cc79541c98226061400780471e4e111c709815d1d6e13fc7408e130072110c8298f2906e6072424685dd0cf20fd422e80de8393110c7098e811e5217743de8625076617841438f2a8227011c7938443001e011c79384471c26177422d8eb702ba3b9c0db800503ad037e0729561013d011e0078047084e10bc3a38e12808f3a0423283c50092037c02380670225011e0788e1300b61194072808900ce3c941238251233e1cfc39c87fb10ea131c2cd8679148a011c86e81a70e86098c1414047857a0e84128919f0e6e3c9407881c9138e011c141828b04ce3cc438392231382066475b8f2f1b823c2a023cf2501ca0224007881f008e06bc0d58f2f1dce3c2c25085950379091e0338f2501e2384c02d846501ca02240078247030a3d3439b873f0f9a1fec26386790549091e0338f2501e2384c02d846501ca022400792d1048e1fd43f987fb0fce095c14e82a5859e09dc1468293103e011c7908f3103563cbc7628f0b0aae3caa14ec1cd01ca0224496829d1e620a2c02385931e5d0a762d6868484af019c7928e1300b6022400790dd034e1d2c14591771e61091e43a84c70b3619e447c41139e4a024c04a809726a23c2c790847f066e249206fc0491c263a0479181130fa601247098f231d02037c089416d887a3ca2089c4650e761fdc4278fab04a209542698f3081bf3c8c709805b08ca010404487d901be3adc029811302da3ca4123851f2625091e02d8ee7087a091c1118f3112b6285c1de82ef2ad9091e0d8813f1e5e145c675416d9d6e0e9c246840900b23e841eb86c309ce)))) (q (q (ReplayFast.packedGroup 6 0x12c02b80071d6e027c07e8f0b01f63b9c00885dd008e219c12882550bd9011e07f81bc801301640038eb7013e03ec773804b008e02ec1288009084e0dcc07f83b1269e1072004c05901760944709804b00ae001c75b809f01fa3c2c04980fb1dce002407c80471e5a039401f8011001e03b473484610e5e3cac4cd855703da3cbc790848f04ae0b447988f2503662aba05dce13000e3adc04f80fb1dce03e4008886701fe3b5a04fcf2d01ca001c75b803f00220164709809f1e564344922409f80b2384c0258f2d01ca001c75b803f01320044042816d1e52429454d40599f92012e7968f271e9a1cec3a887d90022001c75b803f0242001c75b80fb01fa3b9c7858ecf037a136479440478cf23cb40038eb7007e011c02c804b1e52044c24680ba809703940038eb7007e004421f85170a3e3cbc773810901f61d5c39c90431e9a027c0918f2708ba139c025914480b3011c79680e5000e3adc01f80591e5210fc7ea8f2b08c2027c39b87cd1f9210fc7ea8f2b1e5a236479340598cf23cb40038eb7007e123402c8f270177119421480de80b3030c023c6791e5a001c75b803f0022384c76e8f2700b239a4076872b0e6a11843fd8f2b012e02140b68f2901763cbc2ab80471e1502ee072848d099600440098ee71dae043405d40599e5a00447098edd1e4e19e4072842706e601641d887251e5626fc797924508c21cec39f87590ff613242cd810927ea184c2a54109800e3adc00885030a3e497c77340f1801e11cc77280970766058c59340858886140c0038eb70022021402c95210a3e3cbc77381b128a63f8c3988e691f92384a042c09d1f920dca02cc0f1084e003c7978109010a0162084c427093e3f540a38f2d0a06001c75b8011001e123c28f8ee711ce12fc0848e81032e3b920a3c4271faa140c24f800f08e63cb474080e5091e0424773808501fd042604480071d6e004400780fb0362419413b8eac80b3384c07884271faa140c0038eb700760044785810908ba11cc79680ff1d020394773818700b2027a084c3b3126e4572078c4272a41011e0038eb7030e03f4395872d0ece1ce40b580071d6e061c00781ad03563cbc79284a112d625d402340bb88ca3c9c07280071d6e3c2c0c380fd007e004400784b5088e1d3c7094039a0a600e205bc45d08c20fdc0288e8080733c9c2cd8f2d001e00e48348e128073004401c8f2b00ab10f47ea4039aa5e42ec4fe40158a0a18aa003c039000e03c400a8147016e3c9c02a84ff076202ec865948f021215f43298e0f2a8e16f48a640b79e5a02dc0a3c43d01e10056003800f00724cf407890811c26069c7978f2d091e00540a38f2681e3003c00390811c26166c0088f2901e23cb41b9848d01d2005479384ff02de117410684c50bc21fdc3978e691d0211ec2be85dd2402189a0d3c5a50b5209ca0b7c0151e4e03a401c80070b3600440078ee5291e3a041d98e691e561cd42308ed881e33ca4796800f2102384c24680f1002b00e4003859b00220054a9790bb10e900e601c819f1d01051e27f9052808f3c846f08f228073020c0238f2700aa061400381950396074c78580391dce484c98940ff8a3e0dca01cc0ff0352384c070805b0112004479680390eaa04440a3848d0916140c7948f2b02db10e47ea40399e5a384c01c80e100221cdc3959245013e39a4795845d084e0dcc1d982d51fa904460d480110eaa1d9c40f9059248209dc1b382f506660dec7924047822203840234111830a003c0888ee702da004476e8f2c82db21047094111832a3c2c07f81a9008206140889101013d04462328f2c81db39a4070909e80b346d46fa4015801e117423285511d01001e796800701e20054023c0831c250056008800f00b603a4a97872b0eaa1d9c00a910503b23cbc0d381b7036a06e42478ee71e163c9407f9059056a0d9c0b74015802206140cf8046800f0054008800f000e3c9ca4a8e130a8a140c796952f0e561f543aa8fa11e52147c7738df51e16065410d40479dba3a02003c0150a8a00540e78007291e0edc01783f50a9a1b2c20c40079c263cb400880591e52140c81e8fe301d210b424680ed00aa005400381350fbe067c39a8e691d01001e22e80591e52015400a8011001e52b42038f2b000e481403b8e810e5a011c39c8f0b013e37d40c28fc71dcd03b607680150d8e153436585d681db00542a2405980aa005486583b107ee117402c8f0b01da02ec01880f90212041477381110b7a4534a0286c90a8504460d483b10022482c210841f22523cac28180db091237d43ab87690fce05bc2288333049e4aca05dd2ad00aa02ec86540ed802a01541d883f7219616144bf801500aa432c1d8899680b3005402c40bb8762249a02cc0552196024c08383b1132e015409a4047832a001485540159e5a139c00784ff1e4e02ec023845d002a42047094015802a004401e952f0e5a1f4402c816c81773cb427f8f27016f005404ec011144900560078429085e3ca400a8e12808f011c27f8f271e5a004400785311452119474081310aa1011e27f8f271e5a139c0088503013a109c21e8f29074e011c05d8e13007a02dca9740bb801e4202023c4ff1e4e1194023409d89fe3c9c79684e70022003c04e8f29002a3f547098f2b085e00f4a97845f075202da04ec4ff1e4e13f479684290139) (ReplayFast.packedGroup 6 0x2f40bf864f26fa176406490490302448426e80c70d0e1c2401a83e107620f6c1db8627013a138498640bf8aee02f40bf937d0bb203248248181224225a41748037017e07b44e440bfa6fa15dc2ec93f703e2265205ec57712d2115422b8557017a13742cb84570aae0ba492c86d3241902f67c582e9069502ee4e4835d1ab601b400780bf018202f405d91bb22fd030636f8859104a030453b92b5174503064d78bf2817f110487440bb817a01b454580bb24aa494c92e8a76817b469c5b2863f0c921b746b740bb8db62a2c92a400f846a41fc3c99373013e2a2c007409f9992330c65c8fd8813b1b3c365862680cb3c0438780650aee25a404f809d017a02ac05d8555038206049d4864f05ba3e8c10190350986189a05ec09d00ca15dc3278e5101b602f43878969013e02ac05d85550e224ea42ee81811f462b14261947b0c4d02f60328269013d02ee8dc86b12a36371a05bcff120f501960328f010e221c3c0ed4065813a115c2ab809723f23fc4032409d8aee22e404e85770ab6138c45c809f0156490c7d1409f8c9e12c204ec5772486115c7dd4085a8b23fbc08395788103059c1ae92d480fb084c0034079a8c2412c4c44061aac61794a5387dc80b7312c622865d189101669778a4080ab277c98140519c6a08b47a5404b8d9a080c028804b00aa273a025c2db040240840258d2903fa392c2dd870303b5014630b805080ab08040fe90210216049c69490ea80a3012c101889c80971b3410190210c260ffc4dc804b254e068419c404b83fa080c16d868925160c8419283c912da070c857851f2492171c25582c68093527471a40479c3a001a01cc64703f5004e19594bf033e24c2008c65d0566211a007cb6b0dda2d649be903f14cd00265a4898f185d001e003843d0011001e0248e13000e3c9c4c8809c800f00241d880390a0610749a193f5010a001c85982471ec9001e00484a51e5e01247098f2d01d23cc424485e1000e016c0098f2b011e004477381b1008e003c791867b04fe28348308f2505ea516445e40478092384c0748f3100263cac0478f2125660a1451a92c0801f00242528f2f1dce06c40248e1301d23cc406c80db00b6004c795808f000e3adc008800f0e561cbc3aa87672b3e252c79282f5072e421c1bd83af1e15003e00484a51e5e3b9c0d880491c2603a42f080071d6e00ec02d80131e56023c008800f285e011c792828b141a19e425b934f1db609444888e80808f036406d8397230622ac132827525b210c201cc0071d6e0124709805b0012004c795808f0022003c0408f31092e3cb407480390e4a147c7978ee7021203ec0d887570eb248dcacf8aaf0e7209dc13f8f251e423c8c1cb82cb04a209947fd8e80807300e400483b1083a12942a280131cc500e600480810762004c008804700964fd401c841d0bf617c41f884f7019e036c3598a3b0f764aca025c0132349011e2cd80491c263cb407480131e56002402584a51e5e011c33c805500a23f3cada810880ab3cb40098f2b0012012c25283b11cc602da023cf2d001200440238ceb00a212dc51e4051802228a2025c00907621074023c52f20a500262f78051030a00247408f2d008e012c07480548097004c795804b1e5252b43ef873500a206140048e81008e001c75b8011285e015603e8e1280a3011c02881b7000e449a028c00f008e06dc0eb8007297d012e2818047000e439c76b40479e52003c773804b008e141c7979105030a43dc0048e80808f004c7958f291dce011c02894ad084e02fc0254051800e3adc07d80131e560eac2498011001e1f5c3ed87e71fc6113c0a484af1bea54c417a8f2f1e163c940498941210e4aca025ce13008e0dcc0038eb70076004c7958f2900223cb407480770e561f3444a40479dce3cb422e80131e56003c230845f1d023c9c0288e07164e222c0c281a31e16012c0758046809706a40038eb701f6012c13187568097001c75b80fb00263cac794849300c2023c00884af1e5e06ec7e48e1306e600ec03b81c902221caa023c26f1e45004e796805900aa00440098f270096384ca9787350ff61cac3ea872f01d2016c02c80471d0201e404f8ee71dae06f40db801d1e16022c05d81ad1e5e128477940bb891a004c7938097001e41bc13b80dd09463cc4557866104fe3c843c38f2308ba49d204fc48d00b2021400880131e4e012c709952f0e561d5439780e900b6003c2578f2f0aae0c447858277011606a48374085800e3adc07c80fb01e501660098f2700220164395952f0096384a02cc50300263c9c3ea87551f423ca428b81091e5d012e060804780263c9c0038eb7008e140c02580591e523cb400480e508ca3e842468429030a061c3ec8f0b0fee05a415d40598096003c834404b808e140c04c8089000e3adc008800f1c26038400481871e16012c24f83b90a2e147c7568f2f1dce09dc07d81b120ca12744ad8f308097384c28180131e4e001c75b80111e52225c43f872b0faa1d548b080bd13d6514c1c44047800e3adc02581bd1dce155c79780071d6e03ec0098f2700223cb4023805580aa3ca2023c429091a12bc283875f0fbe4582009c0071d6e00440788e81010a05b47948f2d001203940c38f0b1f92384c1b9887f0e5606f47738013008d012e78581870011011e2ab8f2e8013002479180591c26)) (q (ReplayFast.packedGroup 6 0x23ac595894d128e0d5c1559555150901e61438541200a022c044808d051639dc73f8e7b1bc60744467923900f239d473e8e79085608b4595428b8b1a0a1e2a09005280e022c04794b10c9e14dc54e8195050e11dc78a42878116022473f8e7b1bc639e47ea875303e10a164ed870d065e2bdc0d1823b1386247c03e88dc805700ac019885d206d09fe82f8417064109d64dc86cd0a660b6c810805305061ab4353913f04ea1eac2c283fe84eb1b3414185b120420464299827f04e90a0e16d826912da0ae213fc61f210614cc06f86a70a3e0f7a13ac61f19e6338c8488cd8843f04a40d341b585ba1e6a069c0d302b6087c0da864904a2172416d8a6925c22b543688275154a446c2d8840c84eb0b6c00290370656537c298944881a7192413a83c501a61b7a13aceff043f09d4128821f04f32dd49be8dba84eb01c412885c9297e0caca6e94df1272488416d82750c92094410f92e10bd6324213ac15b05b6192417c85b11329087e036821e836b0614034835b0c9209442e492950ad60b6c0da8005297e0caca6f806d00d24b8429885eb1b1106d61ad864900d24a5403692e1226e06d436c86bb10d506d62b5806d0c92216443188250f9617342d88275212606d465a427580da2d4c0dad31f13b1057e0af8647036a09d41ad8a1e84eb057c56786470ad228da0dac15f14fe191c2b88a3682bf2f9c5b18cc515a60aac84993cb1405029e75f8eeb02ba3882050c64f0d2100c60728461078e028200ec03100560074019815e80ff076c03ac531025213542c1807f026214bca8781a5015a01d4367821d1d96504c29681b50762029a10ec531000901d6298853300ea028c31440758a6201d4299821d0c4101d626a813100fe160c0d280ad0a6214bc299812906623b2ca0981b5014e384403a82f280ff04c4298800509aa543c2c18129012614c403f8279036a09d429784d503fa20ca13cc5830a5e06d413c80ad0447126ca419055122506d6299852f0a62114c4c1407f8a6601bc198852f09aa543c01083e30762520c0da807f070609fc111908a84ff14cc9f8427989aa543c2c1853104eb4c741fc426f806e0ba4a8d41298a6204a210ec711122904a610181290a66189a094c20105b61b4c13a827904de053c19486570b020f241ca81290a5e076a094c14f05b604a410e427984ea195c2c082db12163efa13ac26f09aa0b6c91886d3040614cc1fc85750a0204ac4d187c105e2024c0658091000a25cc190426f85b617cc75e40a7814e543a134d41923e1099e2d9813a84cb4e4c05d86b2830f11b434f818684c7177492b4257a222092e087914c848f310403e8b62848b0f449cd8186847729bc71983a28447510c4aa421b917e2b2c05c8d02841b2b1c2b78d4683ef372c7de41f19656340c156938e80c30a2403041ed820e0654abc41d785b640844bd885c839f0d6488f88e8839b0d4497f41cba55e269a0e4c5ff1c3906b674c80eb01c637c2060c0c1032e3a820d5c6b7223905ae159816a802318e4008404b865a012a0d4c61f0009069e19689b88347001430e8ad883130eb42df40c1836a030208bc4e5022d061e2b684f28293160c1f6404386ae052201dc03b008502ee08780ba82ff06a4a7c4173806a1eb20b7c56f0e3d05b61e9862a82d7190c831416986b206320a4c645239d051e89781728247150400240f185b60c8419181eb01e24992090c5dd0f29044e25c8992803f007c89f410b82162272088cd8718750426376920e81ff3cec5b840fd93ea27a207cc2dd01f20bcc54a912f0c5618a4080936681f303fc0bd82dd27be47fc096912f000a0bc47f781fd0c9a058c6e380f9067603f207fc05305ba00144b18a5f0476258c04e912f0bfa18a207ec2dd25ae18a207cc1ed05ba03c407993c50c5103ce16e8a0b0e4103c616e8a3906320c749e288da808b0114a338486813f0d6c04f40ed9c3a01f206fc6cd05b6495a06ec8451591030e07281ee808700fc0218dea8183065c38b40bf8b6a3fda05ec53f066241b205dc30702ad02e62d6870f120102be49b8548813f15c43258850810b49dc71440658c360012007c00f00ca22b49be8577010a027c38882dd279a02bc0638798813f003c2bb809e810b003c2bb8085013f013c9e6408585ba003c03288ad017202f403288ad0aee1c3c4b4937d001e02e404e8457006e027c05d82dd010a07c48e481890691027e00788ad0e1e15dc4b4864f12ba02fc04f83790d82115422b8cd701764f3407780dc817f019445685770e1e25a4007809d0c9e07da04fc8ad0e1e003c384871100de4dcc4ae811900ca4df483f82dd1fde059c04f8d9d0d6e104204fc06f26fa08d46d2809f197247d204fc06f046a0b7498f8939145647d44d783490f6e20b41ae8dbc801f0194456870f26fa15dc4b487110e120f1400784d707de0fc404e80bf0bfa01bc49c823526e641fc8e5835d013e03046d282351fb23b4c51587b71b7a20b2060c8191fb6367205fc8ad001e0fbc1f287090c4d02ee1229326813b00c4175400f80ae22b4387806d078a01949be857712d21c44384809d248627e401a80bb03da07c42ee89c91332356c1ae806f001d02ee04e88ad00ca1c3c9be87110e1215dc4b4924313f200d41e281ed0bba02ea05ec5591fdd027645680650e1e1c4432780bf115a1c3c2bb80650e22) (q (ReplayFast.packedGroup 6 0x2ec1b481bd0dd602ba05dcf3705ea43e479f86770cda0a4c33c88771ea9025e24c848f0912161c04b843d1ede514405d80c1116606f47c18f1f143a3d9417a830f062643e479b80291e7e03143c0822d22ee3d52060d4510b0e03047608a1d2832043c0f481528183148428a830728324adc2ea891c817702ec28a80c1060e451a060cec1143a095a05dc1bd143a02ec79b830f0c0e099205dc1bd1e3e22cc7c180bb0c2a451c2fa939300520bd48b58f55045a0a643c08f3e812f1264247849d087a3e3a001c499091e127400180dc809f464c13240038006125424c848f0912161c085804f012e3dbca288f55022a145429080c102021aca060c38704a2400450e8f3f04aa030475440978a46025a080c30721a9025e0808f74809f013c7c4851f0c0a18040db8028809f025c12885f71ede3d5408a8103200228741e085c51e7e043401b8255009e3aa2081c24b036e040a08ac1bd143a3d94a2f8ed682173c1c077c0ef1e09040628f84250066464c548400384a20e1c00140ef8772256a06ec4891e123e547c7843d07720c9a05ac51f1fa902c66e681f6808309ac49c4019a02200640959139008100661f5820503fe15d400c40418082161c30d853b1502080c2ba85310ab607148a88457077202d417886110cda2154752862d01b9010609589270256186c09989d107d614ec29885751502080c2e482f105de0104890933d01620f0c20781c0816314ec2988035040611642ab85991fde45aca448611049a02c45fc4041874a15d429d842709ce37742ad8ddb1ed2115c1dc9347016a3dc4751804107b21f4c39d87f71ef20cd424680e508ca3d3488984c48167035c1ba9283063d023e35c9156811b4e9c700408986a628ba043c35704cd010e1e89493109205aa000c9cb0166272c0008043022a20e2021c001010e023c044808d020218e44dd86350d2e1b6442c879d008603ba080c9d30202270c30689ba8203023c04685b70c6a26ec31f80ef840623f2045c63926dd021e045808700023e9448f408781de022c4a18001010e0cac16d89bb0202062436c93671e0503be05989ca8117250c42c88250f5e20dc077810b13a628144dd91bf000201c4a5f811929ba25bc32381870116487c4c282071386135c172410b80ca274a077c94301de0004038810a81df21643ce812f04a203ba097c94310b220940858641106e46fc47a808b810e022c04794dd06560b6ca5f81fd243e17344e185b10da21acc0978a191e2904be368940516de00da085c8590f3a26ec10188fd01df0224046864501de097c1ad835311624df446440ef8112023412d40b3935e48248df4001850a250c00080b311f9000646e800106b2022c044808d055603bc12e86f9031e1de43e4909281df1e7c3e390928003000446140b381de02cc4d640ef8002230c142894306b2276c047808d0e1615cc521930b12f226ec4e58571214102ce46e8285128600044618359016624bc4ed856b23861dec3bc87c925fe274c3848651001e223c4e58979131a1bb431e8ae48167000446189db01de02cc29e89ac816703bc4ed89ad131a14dc4cf80b30f66200473988ae816715cc4ed870b016600040458909123e2244985832d02164dfa077c0b306a2276c0458089011a15ac8e194bb0eee1dcc4009079067e1a8c077898d1016247a077c9db0002021c48f8203065a075c10f40b3850a250a03cc57905b605ec8ff820102ee090c6e3826f27f24bec0ee400193b60a14000807926fa04bc196812f0166022c04780891d3e03bc78a412f925e01e4059894306fa022c0478089011a0d4447e891f06be53bc78c8ea70f6a06743cf883b0086274c3848901137646fc4e540ef83364dfa059c0ef016601e4044808d11fa065c0e88e89037604ba0e8c9430112023484d8e85055623720ddc32d1d0d04be4a1892f06be247a077c07928b502ce03c8a891cc201e4077812f281e11dc059802121fd04be045808d0dd23c3203cc079025e4b24043817b1cfe022c04680891cee090c0dd8eb1280215e40bd94c70d961374a6741bb95f23eca097c079010e074410885331f6a135c0dd812f02f23e8a108c203011e02340368943125e26ec4e58351214107462bc83ff042226b20ddc937037619aa03cc0790ca2531203cc079135a274c05681d1097225e20e8c08b011a3c3c13692ed0dce3c5a03cc0790e1226b40bd80ad12f2074449f892b015a022c04686ef06a2274c4bc85691dbe190c3f687ef20f2214c349833e842325e44e981d19396023c044846b0fda20d483c86430116023431a892f12861a84a054079833a09ca000c70b0afe0004139870b1f72022404680791cc239c491c90ad0aae14dc74881bd1cd6141c4cf407984d6501a000c70b050a01e42a081d1042223049bf837d0112023429b9005153a3d948d0945b009e37947358e89244a00020e8c079280e18dc2bf870b0112023429e8537200a074454e82f30d620b7c2ed91a114ea16ac9fe8fd51d722a5a03cc54100f204c409694070e16023c044808d0bbe0fd41fd847108f63a34460850880f304c4a0386370a82401414380790336074446e828d05161a34166428d851a0a74039888d0556222214ec08910b50a360478089011a48e47468def119e08b4741428b811e02247498e971bce10ac91c8e9483a3022404683011266) (ReplayFast.packedGroup 6 0x2eb41598af2803712440614003812a006c101800319ee01840318cea803700ac001806119d6007c00280950d7e0cb4278802f003633dc2ed802906022ec438a91cd0db500be015800300c233ac04a86bf003e0cb416d800500aa1b440178d030c5607c45d888c70b7a196c10281ff0126182c3a288f71fbe1c9c092402f800602e467b8bb7012a000c2c88cfe8057001400f832d01f200bc050850501724df401540a1a6fa076a017c02f225e001403c81da805f000c1018cf7003e0cb407c86510cde14149f58565005d025600f832d018101860018cff0006018467b801f065a26bc414885f0dbe3412030c0610b7a000c4b0878880c3001400f832d0c52189c02a80298146076a00fc01f00a6408200fc0290006082400f8b2b000a018431382031a0a1af442f878b045e03bc5db40938412025459540618052000c0308ceb0412007c59580050126025687d860d03e208bc682878d0d7e4a42049c061003e000c1018cf719d63414031c6bf20350186001896100520b6c03081eb2042049c096801f1c96453c2f9862680c31b4c014801f2042018410181290c4e08042f98be880c34084014800305b60184031805303d60374391406380060184810802905b647c40a78053229e43ea030cb2b000a024c04a912f2a96248c49a88ed28da0aac06f402985b60bcc014800505b6018436983212a960f2400f957b2a3e206c09989d10c4d00a600282db00c21b4c190954b064a05441e48029003e4084096914f0c4e18ac89f87030a4a479c0b6868726fa417a030c06300c24082031c2db003e018c02a92d701e60b6c00f806300aa4b5c3688321038600a4002923d0e4e0e0414f8eaf26ce18ac7f580a10055018e8108a5300c3007c16d85eb12ae18a2025c00f03a900a600f82db000a0bcc10180530c4e07f436892d706420414aa581c3006e243c9e48028803f001400f80610a6e04a4025406185b61b34179899d003e018489781fd05b61b3451c85f305e6014c6eb4061803e07f416d82f300a6080c366800500c21c0438484a70c4a17cc6eb406185b61b3403080cb01ae031406c92830be6094c35940618d9a0b6c0028061211e0c8a030c01f05b60bcc101831900c609a42f986250ca2105a00fc6cd000a033c03082cd0e12184c00282cd0d1a412c16d928b04fe0c9400f945880c3000c067955319ee1b34595800505ea01841999459206e44dc02987c11272081c87d86ad2396078c003835d01f618940f885e11e723814140877f0f22425c11f89af105a1f2c9b28c9c803f014c00f806281f71b3416d86130506437a030c0031656001407d806101df0aac64e4061800a03bc36682db00c20c9414d904480c3033c0019137206e001407791490e4e554c36682db0632070c8c0800723c20a7c79c8f4b03ca0404030912d0e8901867a582f51e8a08840308df3074e3d0a080c625083e09d42f28f4481f7000c5db40ef819e1b3416d90f30641037e7888f39066e3d02067c00312c2062430782248193001464e40c18006341201dc6410d6e0acc0e7402f8006001410d802f252a288c64e402f99362ac46ec8cfc8057000c67b86b7110a00144688b2b060200ac94a87e48057000c553823d10d614bc36889b68037034c5db400381820bc4064910900561784060900501920cb400d802f05ea1c0438285db0c5619e434186510d1a088409c87e314ea06b4001830f20ce233ca8a871d138a16ac000827d035e03ec01d82ff141a03bc0ae9061009f12640274003800200bc00d80c9200a00ac2ed87050e020304196862b0d06088453a868d0fc606b409c803b0ca219e42f080cf000a0bd4305813d0d5a017c13d8fed0a9216ac17f852d01be04dc18591c9138a28340d980ef045a2bcc0018f9e81df216c4908e431c9e387c23288d281bf14b43a0830b15120a82015c0c101920cb401580c1065a189a067c6a90da63fb42a440c981820cb400d80050a96153445381da8183006c017900507bd007e36982db21f6007a02ac627005702e4314401b8bba0304017801b065a18ac02b86d105b642f4131824900aa141434382210192081a00dc0570da20b6c85e8263142a00ac110801b006d0326094854a80ab015c02a40c18bba189c19680df0a6626e200dc057005a006c1038581059100be0678033077a008416d802f006a392c1dd862f0846036406491910d9a001406086270172077a067c2db019e032408040cf819e03bc002954b065a0b6c0818377021610842a484d71fbd042e20d956d0baa189a081c00501de1c9c16d810186821072077c9a905b603bc20e842101b217fc2f88ec281df26a416d851f0a260ca4077841f01b607d2077c2db0a3e55b4301952a81bb27842de8206819f26a416d80ef01ba04040678626820326a416d86130842147c28987a281df03bc31280cf8842107c067818881df26a416d80dd9fbe17c42ff8e5d28224b5c0e1852502a9030636685fb0c5101661be93f700b102ee7e6895c816b080448d40af8f964bfa04bc32f15ee011a027c04f093a123c7c7404f9f1a12447c840038006125424c848f093a013c78380ef1e11013e24a848f0912094404b80af0a3e02d4211841d1f2a3dd43028601009d02be12880970932123c24e84890b0e3dbc7c79451015e3b0450e80bb0202506205dc2650dc62a52057c30f060e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c43187cb212629a2034c6df10c61f2c42c801b00d204248498137130e050a09bc56f16910426084856f17a5042600d8a010dbe216413c86b501bf32fc41e4069995615bc5d686df10b2006c8038c5a805326bc665401b8036056c36f88630f96218440e885905ea034c13c86b500d204249be833314f22e9c4798bd907160e3c52585a304fa06cc1b5802880d3006c9be806d025a1b7c42c8825135e2f3a00dd37d003601a436f8859104a0b8c2e48995242616c40b3812b01be003c5f085cc825f1ad441e86950d3a1bb454393ef1106294206fc6df10b21dd441285c90b9a1be4323831506e20a5c06f811d02d1006e095801a825b012c06e412b8a76037200dc6df10b2209400d8441025e192490f812b1956050c55f80dd0c2a04b455d412f88821b7c42c82790b92198c097889b13ee29cc4388bba825f0c548bf401b8a0a006c36f88590f5e04bc36f88630f9609e44ff8a7f026e32ac53588e8826f1b7c42c87af004e39cc3208bd4825f27c452b8ae91ce62baa00dc5050b3609e432492950dbe21643d78825003608344d78ad71ac639cc527401b803604b636f88630f9621643ce8cab07220d748e582371085006e379827901ba109c32486df10be0dfc42c879d104a541c00f865f14d239549d2850d00362282095c27909ce1b7c42c8825135e172493f8ac3252504a632390d2824b2f1c2b68bd280ab1da402a412185ea03b46d640efa0324022068d1ff0c9a034412080790b26257a073cb09000902be388865125d902a600280af0b0a05dc0fe80a8815f001488780e707d2048203ac2031b4a02b42c28cd100ea14146d9903b0c8202bc64b820128ea0b74077882d0f960e341ae8349048649ba057c2031b4a01d42828cd106a202ba03ac2031b4a334432b807500da313c6d8800f192e0d448fa4075809601d2057ccd116e636cc32080ef015e20b2090c005140a36cc09285771b2a2b7c0258d6b0cae295409094ab0f89049631c8db08243325c1aa8733023a15bc35c86ff21e2241c3bd8d7d0b0e2e2c0c6410d800a0b74a2c81ed26f104061fa80570d8e15f432b8482812b012c036404d95020372025c53f009a1854025853b009a18440808da5021a4dcc5f080951b2a04842b58ade82431adc4288827022b26bc6d8409595be0d6c5fc404b809a18440868be10a760404025815b21d2025437e811515a502568748be1012a47dc56941158586044e1ad8be6821f4844335410d809a448c1f285c312b904061f28efe809b013422a84570a760f944ae90110a6245443118101280224da080c00f234501362c08a8f27c6188a025c04d0cae137c1f28581020214ec29f80ab290e22ec26d812b0406188c0fe804a82171bec0c94101809a195c26f80ab0b020f94a4384db02560b6c27c862e809b01341f2853f09ae2574808931f05b604ac317862307c2249a026c53b27c611541f2895d09d2013400785810a62281430d813105e2071487d8101063d040e16d832b0bd5040626b901f020224dca88818280eb01d42a541019f1606fc2ae40ff87be004207dc3cd0a760042078c32b15c20db436880f081e7000c52c40ef91321742075c3cf0021018e247806280270b1438886510025037e3478ab4819f006400140c98c2e000a060c3d10801021e2bc8657015a115c1ed8484808729540088003200a01cca21837d1c5100460648ab3000a327406780870c26340c0608cf700861c2c0088b2b0e0e1594180803a8193010c0089407019d030630780ce8087000c0028c9d010e033c30980c101be33dc35b80c91656304c6788087019e1b2468182b30c8203aca928c6105ba2a841008ce722b2010c45d8cde818303241c380cf00da03045508ffc81d72cac06f8cf71a060acc35b80c9070e033c1808bb7059a0d5c0778aa100da2b9a06fc0c9070e033c18086190242080c681806d19ce2edc0f886b906ae493c5738ffc81930e1c0ed40c1819e14cc5508131200a289454e8f6514f9021e67c85e100062cac60982130006033c54e80468023033c38280111a064ea404380df19bd021e0758cf901e6004468180cf0182186467b8005060203240438c0a81e700446818651176d037e59580f3019e15b42b880fb01be084c54e800681932cac06780111a06186467b8e650191037e07580df019e338c5508aac81f7004468180cf0182037c6088aa1150503ce06780111a06037c00280c1036903ae06780110c26340a008c0df000a033c33c800305ba1e6c00886c90c1e03eca2c80f300a601043598ac52396036c07540fb953a033a008cb2b000a32740018c1319f2004467f40f3a25e0b74a2c81f90e06014c02088b681d75404757834123cd037e59580eb019e1c141ff8d03000a037c1598c9c81bf03ac32a8005000619a4067870507fe340c67b86b70cae18dc0648cdf18c20d44a9180df0ada14f467340ef819e000c334837d0dd63d02075c005193a2edc67f8b2b01d633dc2938c6081d71c1406793451a06001416681f1000619a41be860f0cda26847a740df8602337c0898cf081bb0014001806e819f000c5548d048197179400340c3a2161672014c0eb091e00a2060c61f000502863088002812b360c049c0d317bd00060008a0c80c70004861406180021d2a02ac0010e8500be000881e80570004837402980021d2200fc0ff2172) (ReplayFast.packedGroup 6 0x2c06e8205003501c63088aa880d7002c101806b001602e40508161003e01c4043cbf317ee26045f6407180d6037429a800b01423c0c29d93490dbe216405c80270d6a021c0388d39005a34ca043cccf22de34449c54071801602e400f806b0dbe21643ce8a0301ba0284213853b2692217c1bf859b004e2a8c3408385097612b4233807106ae01a2038c26103de254a035c00b0ae61d9403740698016332c4c080a1198d00b632e88208037194c1f392f703c1004e101800b8016004c56980dd001643a400d802d00961ad443586bb0db21ffc5f3809f1a6100b600d8013001600b40898ad2805b002c016806921d245fa034c01300164772016c01b00162aaa00dc01300162b4c0168d5d003635cc35f86d910b21ebc7398a488037004c06e80270a6a006a016c013004e04ac00dc00b1b3e006c36f885910c220740058d8315a61ad406e804b1a6255144f692330bc6368a00dc00b15a6360c2b58d9f0d6a357436f885910c21ebc41b881d003634c42f395452466292408e94cd156e27b4277845f1b461a7ca6086308037002c6c18d5d01ba109c569845d14921b7c430881d0ec621643d7856b0016292c08e94cd1ce62adc0b2841509de123c03581b109a20f5c2c7880d0f9d004e00d800b002600b46d18069001631047d281d31b0626f403888e31a6101c67dc839f01cd01a6009800b1b46367c4de801b005a074c06e86df297e537419590f510b2217c0fe8119024e058c6ae806d0f5e20dc1bf84f5010e34c487589171b3100b6005802d26fa323a016c00b17ce0d4c5f081d301ba002c874917f012a4c8200dc00b004e1b7c43187cb00362f9c8498cc48037004c013801b0cae129c06e82010b0a1b7c43187cb001633146d188bb07b601c40e68c8e8037004c06e8e5902921b7c42c800b0d6a26f46cf8cc51b46308c06892470115004e009812b0026228c31b8505113e1b7c42c801b001643a435a81d31a9a308c41e401b91e2004e0168651002602940374013805a004c00d916701a1006e32891df03324a1a009c0dd0016360c016801303960524025817902e9004e01681fd01e2004c2bc89690402371c036801b018607f454c83b3114a01a40b1401b80da00b40fe80f10af225a41008dc705b61b5c45d8e59006e006c061d3fd0b0e030a078c0af00dd029638892ec805b00b40378711014a18dc809927e814b00b49be80dd0dae002c874806300da0b0c00589fb191d018e09885310ee100b606e937d00161b7c42c802d21ea012c6a68062805b029436f885926fa1b5c00590e90d6a01b441e8d4d29ba0caca6f8207005a079c2a340a58dbe218c3e580270c6e49fc2c280a523be20fa052c00b21262f9a031c00b21d21ad493f93211079009e0318027014a4df435a8b6d15e629a4105917c814b029407880270b360374101804d130e012c52d874d15e62ce4325917e81e3002c5b18b13040631441018987004e166c0368af3287a45fa06fc61b01b9034e30880dc815b186c5544027804e2d6c03780a5164602e45b88203015a02845b340ad8dbe217c1bf8af314da2db2013c00b004e2d6c05c8b62804f2d6c01380638016080c5b1402780c603745b889f10a622bcc5a486450dbe21640e98a6906b6009a031c0dd0a76018a052c00b16c5018e36f88590f5e27c45a78b491ce6074c534400b80c6135c005815a8053160c8ec94c88017002c32386df10b220944d785cd0b62487c6d482db245d002e00580291a71018e36f8859104a26bc0058063025234e2031c6df0462216200dc021006a0f0472585468017002c06e801b0cae130a005c6df10b220944d7806301ba006c36f88590f5e02b40fe800b014a056c055800f00361b5c38a8f008157537407840a580960dbc01b818124262b6c5288d651ce635e2005c01b0dbe216406e8063015a012c32b86b507e6002c448903318aa029437c9172814b31541f987ff10b2172406f88508017037402580d301ba056c031801b0dbe2164056800b009607f40558037014a01b404c83f305b61dd43ff86570d6a15dc2728a0508fa315422a88510212045c085958102ce063c56d410b8aae0b9c2cc410980da1b7c430881d10b21dd408c95110216161c56687fd1581029600d80a50cae1b5c78085770e2a52fc2d3951081bf06ac805400b81ba012c00d800b01a71b7c42c87af104a0f142e785d10d3e1be42768d64815b02b410094691f4501c60fe8177006d01a6056858505e2088a031c6df10b220944d789cc803700a400d8bf280531b7c33e88588037006c06980710b92037419582db03a614ec8ce401b8dbe218c3e5801b005209e400f838e80531b7c42c88250051006e00d80df00d2166c0698b9901be01a42cd80d314fe037c034859b0b92057c06e86df10c61f2c430881d01a619e413c8bad0ad6109c47d8f5315e60e3c1c5804b054e0ac41b08bd328de018c2ce40df821204b400d83f322fa09e435a812500da037a092c505021204b400d83f322fa09e40924109825a1b7c43187cb22fa034c09b810921262ce444d8b48826f1414069412d825a291c8be88250b9249fc09c8137078a3bfa09cc12b01a504de7698144824b172435a927f024a20f2084c0dd0dbe2164412853b1956226c4d78ca0812710f47ac40698126037429d86df10b220940348109135e2a7a084c06914fe)) (q (ReplayFast.packedGroup 6 0x3040118087040605b4026863b02121adc00980448077080c011800f02da0304043803b0175054e0438359018100ee084803b0199053e8078e72817f02dc00e80bf029e036405d8ae102ca033404f8087003e009c156800b042605ac08e839b05ba2b843d282f11d69053e05f814f0c2203e20a7c01f003a02fc0b6810902d6027c05d816f010d02fe05f80d9803a013406680d90c7e007a06cc1510212027c043801f0182541c9c640c5836e05b205fc109000a186c0b68a33036e059203fc04d021202fa00ec21d0a5e01fc299801d02da14c40d68005152a085400781510375028e7148073019900762998531035a2a542988533037a14bc466801d029e003200ec5dd0a6214cc0de81ad09aa140400e900501b100760d685330a6206f44668203003a028c5498a9502d6401417e92bb1d3a02ca00ec1bd09aa14042988533035a147c00e80c5224a036200eca95003a054a0dec1310a6214bc52941bba3ea01320dbc00f003e282404341b58c3a000a0d6c531000506ae101801e82f70d44060417786ae030205bd37d004705ec05b81d3004615fc16e820102ee0d3c137824109c6158422c895e816f1e140d5817b0af202dc26e85610aba4dc416e93c8816f15e40bd80b70ac215742509400816f041c27184e5016d06ae0d6857902f60594101816d08ba06d405d819d009a045c0d5821908964aac0af41b580f21c620d6c785016506ae0b681650b6602ec0ce81170eb5067605d84b90141037606e80df056601c20cdc535000905ce0b983ca833321cc0028541013e00142a081d302d60474043418f8aea156a0c6c42707ad062621383d4830f109c2634077884e01da008c42d0021060e217801080e701cc008417d88060042081c103297d05d632382448063122c01840198c3a00620b9c5c908c5018e002887300c502060018112808b283c0408948802704740b5400f82fa003c0ba804b0022060c0b9856509ae3acc766841d002605b41f78653041e10d417883de802705d4025800f1d9a060c0b984d71d66107400885650026193c002800314b201141be811312a9004e2e4801302e9060e0ba852f02e5003e0ba804b001e03e20bec0870ae202ca0bac0870ade027a0b9c0a10ad6021a065cdd50196377a090c0a1018225240434079815e01e40dc82bf115101e644880af28f2224405781db112206e405781df254e02bc03c93f681b3004454a84fb07bd02be00280af00990346068807100d6191c01640af80ca05b416287110ca202bc348865b0242036491641218c2a02bc8b182c50e22194434881e90a0a0762057d0cd015e0e4c3888651058a196c032816d0e0e16b4182940f2562036611b8928815f1854963822b0e2219441628615015e036c06c87070b5a0764383940f03324ac40fe9457049d02be1628651015e454a005c00b024105b60058da48153002c0544075801601d208ac00b0229033e00580ce8087002c0214019801600620b5c00b14a90446005811082cb002c6d6416180161a620afc00b0f510576005866682b7002c472415580161d820a8c00b0469053e00582c0828b002c10b4143801612ca09ec00b02f904e60058432826f002c275412f80161cca096c00b0f4d04ae005903a824b002c5e2411780162152089c00b2885043e005876e8217002c28c410980164dca083c00b13b9041600589d681e3002c6b640e78016307a06fc00b194503760058d3a81a7002c61640d180162d62066c00b16e5030e0058bdc8183002c66840bb801636ca059c00b1a7d02b60058c96814b002c6be40a18016365204fc00b1ad502760058c06812b002c5c3408b80162c42043c00b15bd01c60058b3680df002c578406b80162d1a034c00b1acd01360058db0805b15a406040278016313200fc00b17f1006e1558c0c8027012c315400b8016034c009800b009a009c00f8ae1004e004c00f801b01ba0caca5f8531038a02cc08740278016080c0058013009a002c0098aa9004e007c36b802d11260fac29880bb12ba07fc1778cd70daa4ada016c0270016004c55486d70a620274808931f0daa0b744f2402780e2002a009c00b01a601a400d806d001601ac1f98027002602b44d5806e804f01ac034801b0016009c101935d015a021c5f9802d17ed021e1f9935d00da021c64983531a6a1b6a043d35d00da18fc016917f06a63252037cc9122fd01ae005820300d2006c036802726fa01bc36f88590ffe01ac37a808701162fba043d37d0dea1b7c42c86b5012a1b7c3ff937d010d01ae03686b500d64df403686f1025d025656e8d9304162fda045cbf30d6a21ec56d4087a6ba1ad40168bed10f62b52016c02d11a901be03480ad001501a600d86d70016081416d806900de17042a3406f803e52fc034800b06560814329858512fe05cc4cb4069803e0374005832b0c222b841f994bf023207fc1028203003601a436f88590f5e01b435a894f107a2f041818dc309de1334766857703aa278c083810501660332034c0df0015007e00585db001601a406f800b0aee159410186df10b21e7435a8bc100de20f42bc86ed150e007c5f98a031a7101be005820304f101ae69a883c80d3002c00d80df0dae1c54383401b801602e40358653002634d400d80dd0c220f9c0f0809903a601bc00f86df010e21643ce852900d2333a00dc01300d6) (q (ReplayFast.packedGroup 6 0x5b400580fb004d00b6016801f005a0134084816d0b6a004c0a8800f027500ce0098080805b00b4005804b0c56004c000812f02da1adc022801311220482016c0130002002c0258080804f004c0ed4023804a0c42009c00b003a0014025801902da008c19580ab299204bc0098905024a05942d98137001e07ea011c00b000a00640118027000a002c00e80230daa0064016913709ae2472016c00b000a0064016801d00461b5401882dd025e03140b2403180160524176402d8016008c0028019206e009e05786228047001401180b70026002c025801902da01342da810902b6009c016801f001e0b7435b800b06b6214c43780210f3e1de408c819102ce4c0412f402d816e021a013c013004602dc043800b000a012c00f809b0165008e009800b000a00640318137001e05b402685b50212012c0ad802100160014025804d00260064031800f02da1adc0ad813709ae231481b85b5026644d448783dd08260f0c225810b217d0086516895c8027001400980af0016012c00c816d0166028405d8f350229004e439800b813e1ae40668021003e008c005801302d6009c0528aa310921ebc7398087016e00b2013c013013e1ae40668021003e008c0058503017e037c013401380260014018802102da007c0118033016e021c1ad81ba806700840b680cd0016007c15680ad09020132018c00b0cf2184408b402d825e009e04480ac804b035c80b40238026002c0368023004a05b4026800f016e008400f80cd121a02b2011c09f0ada02ca010c09f040605b40058021016604a4415881d100a1fc42b6815f00461bbc33c801300623f6c1aa808703a60674050846903e6112c052857909ba156c2c3859e80470084059800b040605b433c80310ada0f44094882b100a009c056819d004611bc043807f031613d2013c013000a06640ba84cf0a6a0292010c0210d72027a010c021010e003c00980a9015a0d54097803110a620a4101811502d9008632b80131f720e7c0138163006a00cc010926e804f0e84048400b819a02ec01b803b001601ac013400b8016004ca5f811900da02bc0328d55018603c402184cf02da537c01684ee80cb027c0058013297e0464057801f014a010c763816d29be00b640188291c7a040c0b2400b802602bc02195530086004c057800b29be079a005c013000a18545028013015e02fc021816d00ca1c444a280070062044400580d3012a00b404e4065802602bc037808b06a60342013c00b004d010e03280128077004c0cd80bb00260014021809e806f027c05d8037007601a4050406b9466004a034c013000a010e30a80b902da05942d980a501aa1414059403b8026001429a80a0806f05ac05d803702320474021803a805b0d4c01680e68087021c02680130656004c8b180af017e02b4013801f0e22010ca2e816c80870d4c01880b31c02023441180990af241e448181a48077004c0b580bb006e047404380a5140a15e4059811b009a21b40b640378026001430a801302d60cac01b803b004e237c052403b8076004a01bc013006e00ee0438579140a046c059804d1cae05b201bc013015e02fc0b28567000a043c00f8a050166026c0c98777104e38f430d816c8027036405d809f0086021c06086b90086003c06c803106b2004c034803b006e0b34096806b019a21e405882f11b7d01ae1ae871902ce010c00780a5029e05aa034c031025e43643e188ef0199010e018804300d601a4060809f01661ae42b68071003e0424927835d011e02b417193de811f0304038801f02ee0134084808f0f420abc12c407181820004056812f06a2023c3e592ff019901a603480d900d6010c0188003009a03740b2811700ea04b43118071089638fa06ec0030c2205b403a804d019a243400f40718ca62ca4627406b81b202ea021c04300d302dc05640438182009c071810505b20d44199806d022603640b5833100d201c406e804280d305ac03680d90ada01a403582b30087010c077853502850416199837d0226036401883311ba204aca9140e386660df408980d90062038c03a812d059a2b8a071c0d900da038c32b8203094e0cc40b184bd0c55038e06c812d003e3c7402640df825e02fc05240d981b2000405680d9040605b404f80e301b222440368031009a16d408283c501be03040598001025e1ae44378779107a1f0c3288577117611f422590bf0716021c19b801302d1037e000815506a222ec06f410581b22244036803102f601fa071c04d01820364101816d06a24a9206cc0d90a0a007c08480c100da00c404f80cd0d724e22046c2390119036606c8151019a007c04380e30172076a071c0b301360304155809f006205b40af8a2112ca1e8434d808e81b302dc09e80b3013e15b43df816d02be00c403f40798c8e080c0b64031806205b4022c63b009900de01d80d88063013431f81aa800300ec448820302da01342da863b021201e49a886b70046003c12880870182054c05080010dfe135c3bd91cb0e32080411b824302ce060401b90bf141e3e9c1d2844b007e00c4a9a818e8003027c0118153020a0304043820302da01342da863b021200ec03c86790d6e003c12880a110a61bfc41487cb0ef6011401391cb0e32048411b816706c60d9425490bf141e3e9c1c78497023e413407191b3202a25f40004045813e) (ReplayFast.packedGroup 6 0xb742ae81970c3a1124221951504e20b3c8bb8277005e13040d98020805f0004007870d00260d741d182a31712310460484811891006e0008009002e003c38692ed0c6e15e48b2818515ee2b4400f94e10026553c0028f65001a14fc036835d074603dc179801b01ea04640ca819f059e5454771855d04ee0a4c26683bf124e110c0108c2f09de200c414807b001e004c62040218002003c57b8ad1003e538438680131eca08ec1ae814d0982013c04b814b05f60394777802f0e6e3d3200bc0010352003a004c001001e1c341ae83a301ee003448c8009004100560098b0080130004007870d06ba0e8c00f8271243215dc2a980370002003c17982d70026025c000800f000a1c341ae83a3001a4374a61801707e608ac48c8015002614fc57b8ad1001200e40198d751a6621b46cc40338002003c1ae822b000a1c341d1800d21ba530c00b8919002a007c2258af7002608ec29f806d048e16dc46580330426016a01ccd791b52367c2e58dae806f0004006800f06ba1c341d180051fce007ca61853f127a5602019cb71130e215c5b181fb0b9a23fc415881d13da2ce200fc001001e1c341ae83a3000a14fc568800d003e246414794c3002a158c35884e505e646741008134803f15e4000800f001a007c5688025000a14fc01981ed05e61ac42ad40338002003c006801f15a200942af401f801e001421e8001001e1c341ae83a301ee007c010c1a9059d007e000800f15ee004caa7800502c6006c221823280370004007870d06ba0e8c179827113cd0056000800f0e1a0d741d180f70c324b8a009c1a30001003e000800f0192003c0008013000614e40d34013836a0002007c0010026003c30e9004801f00040078a110026509c00a861d00e5005600982030002004c30c800f284e0b34ab580151c41004e000800f284e003400d9005002655c430980210066284403986e5006a04c485a8215255e160c0fe8b8d1bf20bcc4da80570eda09448ca8a7514c6382400f8e2f2a2a37a471881af04fa00fc8264035801a076a019c00d00361514010c00f0036509c0108001001e55bc00d801d196603ac00690051c561b941fa81db1f72153a009c00100364014007956f284e00342f086250e12004c00e8cb3142203ac0398e2b07ea193c7db81da8027178400d800f2ade0034019801327ea108c85a8fe6806731f42d9806d196603ac26784ed100620a42e7402180e6284200dc00f003631f429c80008037140c00d80210002046430f800f284e00341ce853f19663b1c4038c09181e312c3e581cc805b179496d949c804300040078a110c2e55c430f9427001a387417982e102ae420c5388a45000e007c116843d0091007e84180a68037000400786172ae203b4a13400f80020d7438c9459001614fc0f6400d80021504000800d001e007c385800b200a509c50880730a7a32cc00d956f01d638ac2a78fa91579006e000800d003e003c0059427142201cc80286190406183c166956b1c3a55c4710807d055a006a006c00d001f048c000400d803e00341be93f728b20b74532400d8002007c00780f5004214f4714802d05de00340c180111eae00c68298f58805b00043708e2904c600a67ab802783063d72010c001003e003c385861f14c650aa00fc0010a82000a007c0010e16202400085370042003c00cc2f30a56007a007c001003207f4385853d0a8240147d4858d0202003c00082ef010a001c02386c90c2e14f41fe81c901fd008600080190e163ea429e854107ea05cc7ab4019800214dc81b81570032007c4f880011e8203f43098e1d000e021430f9004803f420c3454019a01a07ac00c80070106021200cc001226e14f42a087bd003214140074019800214dc2a0900516e203fc50b902e802b0ab47644013a00a000c002942712b228440398e2c801f19c47ab400b80021bac000800500060434550853d03b5000600082030002002c05c800f004d002e00580010032033c009812d059a03e419880330f2d003e0058001003200c2000c00f0016000400a853b0141005601b80b7015a0d44097800b02da005405986470d6e004c2b488531052007c08984d70051007e05b812f006e05b40568351002a02cc3238569006e05b435b90c680030004005801f00260074001803306fa05ac0798f5908f2028a000c00b002a004c00e800100060b749eb91370f32257406d907505e2107407f4015802a008401340158016012c00a40218016012c9578131238e03cc179401f8042003c005801f005a002c0078131255e160c00981fd039602d401a853b02923e1c0b88179269900d6005801d0a96003c44f862a803f003c05b80ad02da05942d9800b001e02dc0978013003a030400f816106a201d429d815d007202ca010c00b003a00d40b28021014900d6005800f04a200b610a802d01e500c60798214805b004c00580bd206e1b4401840218016003c098816d0c92004c05b813904a204bc2d9817d009614ec81b80310d52543c1e2815d1fed003e01680b3006a00ec4488013001605b435b803500020554007812f00f2214c41481070242044c010921f02c9008636884d705b651ec35982e50b62335c010403b806a00b401b80130002004c0aa814502da1adc007812f0dfe1f2c009812b071d00de00980c0806b00b4092801302a2003c0b6807f0166)))) (q (q (ReplayFast.packedGroup 4 0x3dcc7b58f7b1eee101401e80e914f6117c46c87e90f9a1f4c3f98189031a061c80e9186805f017c14485e51de23dbc7b18f6d01d200f446c87e90fd61cbc030813f00ed00ae00785e10452001c02f92f30c5a127414485e51de23dbc7b181b101d200ac3978295045a3d141cb8058805b001c004843d2945005e00b80258002187c2f0866c8037003c114800700125354a6b8f610032006a00bc43d0002003c2f08229000e187c224844300920024a5180171ee63dbc03390db1e89005e2f28f6b1ef6019c01e83a700a20c2200ac1b90705003e000801700160a7c148800f15a23d9401289f100022b4430f8b710f62050400a4025802e0a44841800b109a001c14f8051087a00b40008017109a001c0078ad115ee002c148829f0c3e27cc7b28d75188a21f46d5400b800a002c1be4017801a005c002948280473d64010c0111eb9007e0088f58802f000430b80010012003400b80251ebe035c0ac8eed0362017413b80db018e003c3868097140e420c1d18185028e38a41498f61093a006c21d819f23463a6c78980e100aa05fa00dc009149a1794049401780022b44007c00d29050026000800d06ba003c3868ad1074603dc00f80230002003c57b8ad1003e5384386800500263d9411d835d074603dc004818525da15e400b801b0d62) (ReplayFast.packedGroup 3 0x29747ae82f7003d0046000861316e200248028e29000a3d740088f59142e3c6c52e902e803b002c00490051c52007400d8f571eba0044018401b8016002480280271c51005e0058009200a38a401480090016401471480171eb2008c00e9052802f002c0049005004238a2006c0090bc20034802800b1c52006c00b8023a7ea00a200dc009001a002c2f0800f0452001c00d94a3003a40147148f5d0306414c7ab401b8012401471485e1002e44a40144017801240140118e28801b000429c8001002e003c2f08229000e003429f806d004a006c016843d0196112422180490056161c7c581c709121284a2c8119005e)) (q (ReplayFast.packedGroup 2 0x1b841a78041227a48640d081348013003c00a8007800e002c0068009149a006400894d71dd90046005800d000e089c6ba40078022003c0058229000e0014000861f15a20024169908301090046005800d16cd002e0008617000b003c7228001003a005c309800b001240147148005000e006c7ab8011010a) (q (ReplayFast.packedGroup 1 0xc29c8001000a0b6c0039021024e000c36686171365001e00280130069001600080050c2e003c003902b00120014000945900a60b7429f81ed0c3a) (ReplayFast.packedGroup 0 0x30dd60002001c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33480 : (runProg 6 (evenMask 217) (s33480,get4 s33480 0) p33480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4802 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨Z2651,Z6742,Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),Z3939,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z4952,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),Z5567,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6961 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4316,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),Z5705,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3201 126),Z7266,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4566,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1603 u127 127),Z5217,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2391 126),Z5840,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7771 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z4843 u76 76),Z958,Z958⟩,⟨Z1815,(R (R Z5463 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u116 Z2713 116),(R Z6829 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z270,(R Z4028 u76 76),Z270,Z270⟩,⟨Z1177,Z4988,Z1177,Z1177⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4368 u63 63) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1389,(R Z5125 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2225 108),Z5733,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z691 80),Z4650,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u80 Z1652 80),Z5238,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5860,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z4885 u76 76) u117 117),Z1051,Z1051⟩,⟨(R u116 Z1854 116),(R (R Z5498 u63 63) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2783 62),Z6860,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4118 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R Z5017 u117 117),Z1217,Z1217⟩,⟨Z2049,Z5640,Z2049,Z2049⟩,⟨(R u57 Z3022 57),Z7121,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,(R (R Z4466 u63 63) u127 127),Z503,Z503⟩,⟨Z1484,(R Z5152 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2285 108),Z5754,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4706 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5264 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z6149 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u18 18),(R Z4914 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1928,(R (R Z5531 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2832,Z6894,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),Z4194,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5058 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2125 121),Z5666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7178 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4512 u63 63) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1556,(R Z5180 u84 84),Z1556,Z1556⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5782 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3434,(R Z7740 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4737 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4815 u76 76),Z917,Z917⟩,⟨Z1788,(R (R Z5430 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2659,(R Z6754 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z4957,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R Z5571 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u116 Z2911 116),Z6973,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5109 u84 84),Z1372,Z1372⟩,⟨Z2209,Z5710,Z2209,Z2209⟩,⟨(R u126 Z3301 126),(R Z7286 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z659,Z4582,Z659,Z659⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5221 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2408,(R (R Z5846 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3508,(R Z7818 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z4850 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,(R Z5469 u117 117),Z1819,Z1819⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6839 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z291,(R Z4038 u76 76),Z291,Z291⟩,⟨Z1189,Z4992,Z1189,Z1189⟩,⟨(R u71 Z2023 71),Z5614,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z7017 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z473,(R Z4408 u117 117),Z473,Z473⟩,⟨Z1393,(R Z5132 u84 84),Z1393,Z1393⟩,⟨Z2233,(R (R Z5737 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5244,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3827,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1072 u117 117),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 Z2790 62),Z6866,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4135 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,Z5027,Z1228,Z1228⟩,⟨Z2054,(R Z5648 u117 117),Z2054,Z2054⟩,⟨(R u121 Z3046 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,Z4472,Z517,Z517⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5759,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3388,(R (R Z7692 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1720,Z5268,Z1720,Z1720⟩,⟨Z2560,(R Z6411 u28 28),Z2560,Z2560⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1108 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1945,(R Z5538 u117 117),Z1945,Z1945⟩,⟨(R Z2850 u63 63),Z6900,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4206,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5063 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z5676 u117 117),Z2145,Z2145⟩,⟨(R u108 Z3116 108),(R Z7228 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z620,Z4528,Z620,Z620⟩,⟨Z1574,(R (R Z5187 u84 84) u117 117),Z1574,Z1574⟩,⟨(R u62 Z2362 62),(R (R Z5787 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7745 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4751 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1751,(R Z5303 u117 117),Z1751,Z1751⟩,⟨(R Z2634 u52 52),(R Z6721 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R (R (R Z4825 u63 63) u76 76) u127 127),Z924,Z924⟩,⟨Z1793,Z5444,Z1793,Z1793⟩,⟨(R u116 Z2695 116),Z6772,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z4973,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u104 104),Z6979,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4346,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5113 u84 84),Z1376,Z1376⟩,⟨(R u108 Z2216 108),Z5714,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3305 126),(R Z7343 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z677,Z4600,Z677,Z677⟩,⟨Z1637,Z5230,Z1637,Z1637⟩,⟨(R u109 Z2428 109),Z5850,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3519,Z7831,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4861 u76 76),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5477 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2740,(R (R Z6843 u28 28) u104 104),Z2740,Z2740⟩⟩,⟨⟨Z295,(R Z4051 u84 84),Z295,Z295⟩,⟨Z1199,Z5000,Z1199,Z1199⟩,⟨Z2036,Z5622,Z2036,Z2036⟩,⟨(R u121 Z2963 121),(R Z7048 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4420 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5142 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2270 108),(R (R Z5742 u63 63) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3355,(R Z7596 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z4677 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5254 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1076,Z1076⟩,⟨(R Z1895 u45 45),Z5515,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z2813 126),Z6884,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4154 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1232,(R Z5043 u117 117),Z1232,Z1232⟩,⟨(R u57 Z2091 57),(R (R Z5652 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z7147 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,Z4486,Z538,Z538⟩,⟨(R u62 Z1504 62),(R Z5172 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2325 109),(R Z5770 u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3415,Z7705,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4726 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1729,Z5274,Z1729,Z1729⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6533 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3633⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R u82 Z1115 82),Z4925,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1956,Z5546,Z1956,Z1956⟩,⟨(R Z2874 u117 117),Z6911,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4218,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5071 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2160 u44 44),(R (R Z5692 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3181 62),(R Z7250 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z626,(R Z4540 u117 117),Z626,Z626⟩,⟨Z1582,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1582,Z1582⟩,⟨(R u62 Z2368 62),Z5804,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3449,(R Z7751 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1756,(R Z5308 u117 117),Z1756,Z1756⟩,⟨(R u116 Z2642 116),(R Z6726 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R (R Z4837 u63 63) u76 76) u127 127),Z938,Z938⟩,⟨Z1805,Z5457,Z1805,Z1805⟩,⟨(R u116 Z2703 116),(R Z6813 u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z247,(R Z4014 u76 76),Z247,Z247⟩,⟨(R u71 Z1171 71),Z4979,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5595,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z6987 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4356 u117 117),Z440,Z440⟩,⟨Z1384,(R Z5120 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2221 108),Z5720,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z682 80),Z4610,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1642 80),(R (R Z5234 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2452 u127 127),(R (R Z5856 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1847 116),Z5491,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2774 62),Z6849,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4100,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1206,(R Z5008 u117 117),Z1206,Z1206⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨Z1464,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1464,Z1464⟩,⟨(R u108 Z2276 108),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4684,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R Z5989 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3609⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R Z1098 u18 18),(R Z4906 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u109 Z1908 109),Z5519,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2821 u117 117),Z6890,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4178 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5052 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5658,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7157,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4500 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1516 62),(R Z5176 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u109 Z2339 109),Z5776,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3425,(R Z7734 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1736,(R Z5294 u117 117),Z1736,Z1736⟩,⟨(R u116 Z2598 116),(R (R Z6551 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3645⟩⟩,⟨⟨⟨Z164,(R Z3895 u76 76),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z4933 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R (R Z5550 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2878,Z6921,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4244,Z387,Z387⟩,⟨Z1355,(R Z5095 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2166 108),(R (R Z5701 u63 63) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3191 62),(R Z7256 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4551 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1591,Z5210,Z1591,Z1591⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3456,(R (R Z7760 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R Z4774 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5312 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u116 Z2646 116),(R Z6738 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4803 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1773,Z5425,Z1773,Z1773⟩,⟨Z2655,(R Z6743 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3947,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z4954,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),(R Z5568 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u116 Z2905 116),Z6965,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4322,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R Z5102 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R (R Z5706 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3202 126),(R Z7267 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z646,Z4570,Z646,Z646⟩,⟨(R Z1604 u127 127),(R Z5218 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),(R (R Z5842 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7777 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z4846 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1816,Z5466,Z1816,Z1816⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6831,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z288,(R Z4030 u76 76),Z288,Z288⟩,⟨Z1182,Z4989,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5606,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z6998 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4376,Z462,Z462⟩,⟨Z1390,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2226,(R Z5734 u117 117),Z2226,Z2226⟩,⟨Z3335,(R Z7578 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z693 80),Z4654,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1654 u94 94),Z5241,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z5861 u63 63) u127 127),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R Z4886 u76 76),Z1054,Z1054⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5499 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2786 62),Z6862,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4119 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5018,Z1222,Z1222⟩,⟨Z2050,Z5641,Z2050,Z2050⟩,⟨(R u57 Z3032 57),(R Z7123 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,(R (R Z4467 u63 63) u127 127),Z512,Z512⟩,⟨Z1485,(R (R Z5153 u84 84) u117 117),Z1485,Z1485⟩,⟨(R u108 Z2289 108),Z5755,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3384,(R Z7689 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4707 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5265,Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z6151 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4915 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨Z2838,Z6895,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5059 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5667,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u108 Z3107 108),Z7179,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4514,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1558,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1558,Z1558⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5783 u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3437,(R Z7741 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4740 u76 76),Z811,Z811⟩,⟨Z1746,Z5300,Z1746,Z1746⟩,⟨Z2629,Z6715,Z2629,Z2629⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R Z4816 u76 76),Z919,Z919⟩,⟨Z1790,Z5431,Z1790,Z1790⟩,⟨Z2665,Z6756,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z4960,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5573 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,Z6975,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z422 65),Z4332,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5110 u84 84),Z1373,Z1373⟩,⟨(R Z2210 u44 44),Z5711,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7322 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z669,(R (R Z4586 u63 63) u127 127),Z669,Z669⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5222,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2423 u45 45),(R Z5847 u117 117),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3512,Z7820,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z4852 u76 76),Z969,Z969⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6840 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z292,(R Z4042 u76 76),Z292,Z292⟩,⟨Z1193,Z4995,Z1193,Z1193⟩,⟨(R Z2024 u104 104),(R (R Z5616 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4411,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2234,(R Z5739 u117 117),Z2234,Z2234⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4670 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5245,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R (R Z5867 u63 63) u127 127),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z4896 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,(R (R Z5507 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6868,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4140 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5028 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2055,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2055,Z2055⟩,⟨(R u121 Z3047 121),(R Z7134 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5161 u84 84) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R (R Z5760 u63 63) u127 127),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1723,Z5270,Z1723,Z1723⟩,⟨(R Z2581 u52 52),(R Z6493 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3619⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,⟨(R u82 Z1109 82),Z4922,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1948,Z5542,Z1948,Z1948⟩,⟨(R Z2851 u63 63),Z6905,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4207,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5064 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,(R (R Z5679 u63 63) u127 127),Z2154,Z2154⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7238 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z621 u45 45),Z4532,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1579 u63 63),(R (R Z5188 u84 84) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2364 62),(R (R Z5788 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R Z7747 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4755 u76 76) u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1752,Z5304,Z1752,Z1752⟩,⟨(R Z2635 u52 52),Z6723,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z4828 u76 76),Z926,Z926⟩,⟨Z1794,(R (R Z5453 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u116 Z2697 116),(R Z6808 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4008 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4975 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2937 57),Z6984,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4348,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨(R u108 Z2217 108),(R (R Z5716 u63 63) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3306 126),(R Z7353 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z678 u16 16),Z4602,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5231 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2429 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3521,(R Z7834 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4862 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5480 u63 63) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2741,(R Z6845 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨Z1200,(R (R Z5001 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2038,(R (R Z5624 u63 63) u127 127),Z2038,Z2038⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7061,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z486 90),Z4423,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1447,(R (R Z5144 u84 84) u117 117),Z1447,Z1447⟩,⟨(R u108 Z2271 108),(R (R Z5746 u63 63) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3357,Z7605,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R Z4679 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5255,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z5872 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3839,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1078,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1078,Z1078⟩,⟨(R Z1897 u45 45),Z5516,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R (R Z5046 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2093 57),Z5653,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),Z7152,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4490,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5173 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2326 109),Z5771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7707 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4727 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1732,(R (R Z5276 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u116 Z2589 116),(R Z6541 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u82 Z1121 82),Z4926,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1957,(R Z5547 u117 117),Z1957,Z1957⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6912 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4237 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨(R u62 Z3182 62),(R Z7251 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z628,Z4542,Z628,Z628⟩,⟨Z1584,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1584,Z1584⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5806 u63 63) u127 127),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3451,(R Z7753 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R Z4769 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2643 116),Z6731,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z4838 u76 76),Z940,Z940⟩,⟨Z1808,Z5458,Z1808,Z1808⟩,⟨(R u116 Z2704 116),(R Z6819 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z267,(R Z4022 u76 76),Z267,Z267⟩,⟨(R u71 Z1172 71),Z4980,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5596,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z6992 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z444,Z4358,Z444,Z444⟩,⟨Z1386,(R Z5121 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2222 108),(R Z5721 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨(R u80 Z1649 80),Z5235,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,(R Z5857 u117 117),Z2454,Z2454⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4872 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1848,Z5492,Z1848,Z1848⟩,⟨(R u62 Z2777 62),(R Z6851 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1207,Z5009,Z1207,Z1207⟩,⟨Z2046,(R (R Z5637 u63 63) u127 127),Z2046,Z2046⟩,⟨Z3018,(R Z7102 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z497,Z4448,Z497,Z497⟩,⟨Z1469,(R Z5148 u84 84),Z1469,Z1469⟩,⟨(R u108 Z2279 108),Z5750,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,(R (R Z7647 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4691 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1700 65),Z5259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),Z6029,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u18 18),(R Z4907 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z1920 u117 117),(R (R Z5520 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2119 121),(R Z5659 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7158 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z545,Z4502,Z545,Z545⟩,⟨(R u62 Z1520 62),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5777,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1739,Z5295,Z1739,Z1739⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z6557 u28 28),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3647⟩⟩,⟨⟨⟨Z166,(R Z3903 u84 84),Z166,Z166⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5556,Z1969,Z1969⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4249 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5096 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2173 108),(R Z5702 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3192 62),Z7258,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4554,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1600,Z5211,Z1600,Z1600⟩,⟨(R u126 Z2386 126),(R (R Z5815 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R (R Z7762 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),(R Z4778 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5418,Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z6739,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4807 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1779,(R Z5427 u117 117),Z1779,Z1779⟩,⟨Z2656,Z6745,Z2656,Z2656⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3971 u63 63) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z4955,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z5569,Z1975,Z1975⟩,⟨Z2908,Z6971,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5105 u84 84),Z1369,Z1369⟩,⟨Z2200,(R (R Z5707 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R Z7273 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4575 u117 117),Z652,Z652⟩,⟨(R Z1605 u127 127),Z5219,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),(R Z5843 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z7800,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6832,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z289,(R Z4032 u76 76),Z289,Z289⟩,⟨Z1183,(R (R Z4990 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u71 Z2021 71),Z5611,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R Z7000 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4380,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1391,(R Z5127 u84 84),Z1391,Z1391⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R Z4660 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,Z5242,Z1659,Z1659⟩,⟨(R u108 Z2481 108),(R (R Z5862 u63 63) u127 127),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1060,(R (R Z4890 u76 76) u117 117),Z1060,Z1060⟩,⟨(R u108 Z1859 108),(R (R Z5502 u63 63) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2787 62),Z6863,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4120 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,(R (R Z5020 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2052,(R (R Z5642 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z7128 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R (R Z4468 u63 63) u127 127),Z514,Z514⟩,⟨Z1487,(R Z5154 u84 84),Z1487,Z1487⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5757 u117 117),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3385,(R Z7690 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4710 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6193 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z4917 u84 84) u117 117),Z1105,Z1105⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨Z2848,(R Z6896 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),Z4200,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5060 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5668 u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7185,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4516,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1559,(R (R Z5183 u84 84) u117 117),Z1559,Z1559⟩,⟨Z2348,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2348,Z2348⟩,⟨Z3439,(R Z7742 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z823 1),(R Z4745 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5301,Z1749,Z1749⟩,⟨Z2632,Z6719,Z2632,Z2632⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z921,(R Z4819 u76 76),Z921,Z921⟩,⟨Z1791,Z5440,Z1791,Z1791⟩,⟨(R u116 Z2693 116),Z6757,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4965 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5574,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2917 116),Z6976,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R (R Z5111 u84 84) u117 117),Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z5712,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),(R Z7333 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4587 u63 63) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5223,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2426 u63 63),(R Z5848 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3515,(R Z7824 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z4853 u76 76),Z976,Z976⟩,⟨Z1825,Z5471,Z1825,Z1825⟩,⟨Z2729,(R Z6841 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z293,(R (R (R Z4046 u63 63) u76 76) u127 127),Z293,Z293⟩,⟨Z1195,Z4997,Z1195,Z1195⟩,⟨Z2033,Z5619,Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z7042,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4418 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),(R Z5138 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2241,Z5740,Z2241,Z2241⟩,⟨Z3352,(R (R Z7592 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4671 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R Z5246 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R (R Z5868 u63 63) u127 127),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1893 u45 45),(R (R Z5508 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2809 126),(R Z6875 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),(R Z5038 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7138,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,Z4475,Z531,Z531⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5162 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5768,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3412,Z7698,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1724,Z5271,Z1724,Z1724⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6495 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3620⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,⟨Z1112,Z4923,Z1112,Z1112⟩,⟨Z1949,Z5544,Z1949,Z1949⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6907 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4208,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5068 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2157 u44 44),Z5687,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z623 u45 45),Z4534,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1580,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1580,Z1580⟩,⟨(R u62 Z2365 62),Z5800,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7748 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4759 u76 76) u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1753,(R (R Z5306 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2637 u52 52),Z6724,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z4832 u76 76),Z932,Z932⟩,⟨Z1797,Z5454,Z1797,Z1797⟩,⟨(R u116 Z2698 116),Z6810,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z4977,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R (R Z5585 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6985,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5116 u84 84),Z1378,Z1378⟩,⟨(R u108 Z2219 108),Z5718,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3315 u127 127),(R Z7356 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z679 80),Z4604,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1639,Z5232,Z1639,Z1639⟩,⟨(R u109 Z2438 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3522,(R Z7836 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z4864 u76 76) u117 117),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5488,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2744,(R Z6847 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z298,Z4078,Z298,Z298⟩,⟨Z1203,Z5006,Z1203,Z1203⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7096,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4424,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1455,(R Z5145 u84 84),Z1455,Z1455⟩,⟨(R u108 Z2273 108),(R Z5747 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3359,(R Z7607 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4680 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5957,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨(R u109 Z1899 109),(R Z5517 u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4166 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R (R Z5050 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2112 121),Z5656,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3069 u127 127),(R Z7153 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4492,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1510 62),(R (R Z5174 u84 84) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2334 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3422,(R Z7713 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4728 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1734,Z5282,Z1734,Z1734⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6543 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3642⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨(R Z1126 u94 94),Z4927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,Z5548,Z1959,Z1959⟩,⟨(R Z2876 u127 127),Z6919,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4239 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5092 u84 84),Z1341,Z1341⟩,⟨(R Z2162 u44 44),(R Z5694 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3183 62),(R (R Z7252 u28 28) u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u109 Z629 109),Z4546,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1585,Z5208,Z1585,Z1585⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5810 u63 63) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3452,(R (R Z7754 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),(R Z4771 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,Z5310,Z1759,Z1759⟩,⟨(R u116 Z2644 116),Z6735,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R Z4839 u76 76),Z942,Z942⟩,⟨Z1813,Z5459,Z1813,Z1813⟩,⟨(R u116 Z2706 116),Z6822,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z268,(R Z4024 u76 76),Z268,Z268⟩,⟨(R u71 Z1174 71),Z4985,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z6993 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z453,(R (R Z4366 u63 63) u127 127),Z453,Z453⟩,⟨Z1387,(R Z5122 u84 84),Z1387,Z1387⟩,⟨(R u108 Z2223 108),Z5723,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3326,Z7370,Z3326,Z3326⟩⟩,⟨⟨Z687,(R (R Z4618 u63 63) u127 127),Z687,Z687⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5858 u117 117),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z4873 u76 76),Z1046,Z1046⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5493 u63 63) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u62 Z2780 62),Z6856,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4108 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R (R Z5011 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z7108 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,Z4452,Z499,Z499⟩,⟨Z1470,(R Z5150 u84 84),Z1470,Z1470⟩,⟨(R u108 Z2280 108),(R (R Z5751 u63 63) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,(R Z7651 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4692 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,(R Z4908 u84 84),Z1100,Z1100⟩,⟨Z1924,Z5525,Z1924,Z1924⟩,⟨Z2826,Z6892,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5055 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5661,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7164 u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨Z1553,(R Z5178 u84 84),Z1553,Z1553⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z5778 u63 63) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3428,(R (R Z7736 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4732 u63 63) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1740,Z5296,Z1740,Z1740⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6559 u28 28),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3915,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),(R (R Z5558 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6925,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4251 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5097 u84 84),Z1359,Z1359⟩,⟨(R u108 Z2175 108),(R Z5703 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3193 62),Z7262,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u109 Z638 109),Z4562,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1601 u127 127),Z5212,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z5816 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7767 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4781 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1763,Z5419,Z1763,Z1763⟩,⟨(R u116 Z2648 116),Z6740,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1787,Z5429,Z1787,Z1787⟩,⟨Z2657,Z6747,Z2657,Z2657⟩⟩,⟨⟨Z194,(R (R Z3978 u76 76) u84 84),Z194,Z194⟩,⟨(R u7 Z1146 7),Z4956,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),Z5570,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2909 116),(R Z6972 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5108 u84 84),Z1370,Z1370⟩,⟨Z2207,Z5708,Z2207,Z2207⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7278 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z657,(R Z4576 u117 117),Z657,Z657⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨Z2401,Z5845,Z2401,Z2401⟩,⟨Z3506,(R Z7809 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4849 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6834 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z290,(R (R Z4034 u76 76) u117 117),Z290,Z290⟩,⟨Z1187,Z4991,Z1187,Z1187⟩,⟨(R u71 Z2022 71),(R Z5613 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z7003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4400,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1392,(R Z5128 u84 84),Z1392,Z1392⟩,⟨Z2232,Z5736,Z2232,Z2232⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,Z4662,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5243 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2484 80),(R Z5863 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z4891 u76 76),Z1070,Z1070⟩,⟨(R u116 Z1860 116),(R Z5503 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2789 62),(R Z6864 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4130 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z5026,Z1224,Z1224⟩,⟨Z2053,(R (R Z5646 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u57 Z3034 57),(R Z7130 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,Z4471,Z515,Z515⟩,⟨Z1490,(R Z5155 u84 84),Z1490,Z1490⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5758,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3386,(R Z7691 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4712 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R (R Z5267 u63 63) u127 127),Z1713,Z1713⟩,⟨(R Z2556 u117 117),Z6245,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z4919 u84 84),Z1106,Z1106⟩,⟨Z1939,Z5536,Z1939,Z1939⟩,⟨(R Z2849 u63 63),Z6898,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4204,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5062 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R (R Z5671 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u116 Z3115 116),(R Z7217 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨Z1564,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1564,Z1564⟩,⟨(R u62 Z2360 62),Z5786,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,(R (R Z7743 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,(R (R Z5302 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2633,Z6720,Z2633,Z2633⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,(R Z4821 u76 76),Z922,Z922⟩,⟨Z1792,(R (R Z5442 u63 63) u127 127),Z1792,Z1792⟩,⟨(R u116 Z2694 116),(R Z6759 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z4966,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2922 116),(R Z6977 u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5112 u84 84),Z1375,Z1375⟩,⟨(R Z2213 u44 44),(R Z5713 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3304 126),(R Z7338 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4588 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5229,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3517,(R Z7826 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4856 u76 76),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1831,(R (R Z5472 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2735,(R Z6842 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R (R Z4047 u63 63) u76 76) u127 127),Z294,Z294⟩,⟨Z1197,Z4999,Z1197,Z1197⟩,⟨Z2035,Z5620,Z2035,Z2035⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,(R (R Z4419 u63 63) u127 127),Z484,Z484⟩,⟨(R u90 Z1433 90),(R Z5141 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2269 108),Z5741,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4674,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z5252,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3830,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u117 117),(R (R Z4898 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,Z5509,Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R Z6877 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),(R (R Z5041 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5651 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z7145,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4476,Z535,Z535⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2323 109),Z5769,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7704,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z798 80),Z4722,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1726,(R Z5273 u117 117),Z1726,Z1726⟩,⟨(R (R Z2584 u18 18) u52 52),Z6497,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R u82 Z1114 82),Z4924,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1950,Z5545,Z1950,Z1950⟩,⟨(R (R Z2873 u117 117) u127 127),Z6909,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4214,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2159 u44 44),Z5691,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7249 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4539 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1581,(R Z5190 u84 84),Z1581,Z1581⟩,⟨(R u62 Z2367 62),(R Z5803 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3447,(R (R Z7749 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4765 u76 76) u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1755,(R Z5307 u117 117),Z1755,Z1755⟩,⟨(R u116 Z2640 116),Z6725,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z4835 u76 76),Z935,Z935⟩,⟨Z1799,Z5455,Z1799,Z1799⟩,⟨(R u116 Z2700 116),Z6811,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4978 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4352,Z436,Z436⟩,⟨Z1379,(R Z5117 u84 84),Z1379,Z1379⟩,⟨(R u108 Z2220 108),Z5719,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3317,(R (R Z7357 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z680 80),(R Z4608 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1640 80),Z5233,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2440 109),(R Z5853 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4865 u76 76),Z1023,Z1023⟩,⟨(R u108 Z1846 108),(R Z5490 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2772,Z6848,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),Z4086,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,Z5007,Z1205,Z1205⟩,⟨Z2042,Z5635,Z2042,Z2042⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,Z4434,Z493,Z493⟩,⟨Z1461,(R Z5146 u84 84),Z1461,Z1461⟩,⟨(R u108 Z2274 108),(R Z5748 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R Z7613 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4682,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5257 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z5959,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3858,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1090,(R Z4904 u84 84),Z1090,Z1090⟩,⟨(R u109 Z1902 109),Z5518,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5051 u117 117),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5657,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3071,Z7155,Z3071,Z3071⟩⟩,⟨⟨(R Z543 u76 76),Z4494,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1515 62),(R Z5175 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2336 109),(R Z5775 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3424,(R Z7733 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4729 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1735,Z5283,Z1735,Z1735⟩,⟨(R u82 Z2596 82),(R (R Z6549 u28 28) u104 104),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3644⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨Z1129,Z4931,Z1129,Z1129⟩,⟨Z1960,Z5549,Z1960,Z1960⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4240 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1352,(R Z5093 u84 84),Z1352,Z1352⟩,⟨(R u108 Z2164 108),(R (R Z5697 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3189 62),(R Z7254 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z631,(R (R Z4550 u63 63) u127 127),Z631,Z631⟩,⟨Z1590,Z5209,Z1590,Z1590⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5811 u117 117),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3454,(R Z7758 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R Z4773 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,(R (R Z5311 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u116 Z2645 116),Z6737,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z4842 u76 76),Z943,Z943⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u116 Z2709 116),Z6828,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z269,(R Z4026 u76 76),Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z4987 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,(R (R Z4367 u63 63) u127 127),Z458,Z458⟩,⟨Z1388,(R Z5124 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2224 108),Z5732,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3328,(R Z7378 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4619 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1651 80),Z5237,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z4875 u63 63) u76 76) u127 127),Z1049,Z1049⟩,⟨(R u108 Z1853 108),(R Z5495 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2781 62),Z6857,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,Z5016,Z1212,Z1212⟩,⟨Z2048,(R Z5639 u117 117),Z2048,Z2048⟩,⟨(R u57 Z3021 57),(R Z7118 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,Z4459,Z500,Z500⟩,⟨Z1472,(R Z5151 u84 84),Z1472,Z1472⟩,⟨(R u108 Z2282 108),(R (R Z5752 u63 63) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3380,(R Z7668 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4698,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5263,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6127,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u18 18),(R Z4910 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1925,Z5526,Z1925,Z1925⟩,⟨Z2829,Z6893,Z2829,Z2829⟩⟩,⟨⟨Z334,(R (R (R Z4188 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5056 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2123 121),(R (R Z5662 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7166 u104 104),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4510 u63 63) u127 127),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1554,(R (R Z5179 u84 84) u117 117),Z1554,Z1554⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5779 u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3430,(R Z7738 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4736 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1743,(R (R Z5297 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u82 Z2605 82),(R Z6567 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3651⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3927,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z4936 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),Z5566,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6926,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4252 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R Z5099 u84 84),Z1361,Z1361⟩,⟨(R u108 Z2177 108),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7265,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),Z4564,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1602 u127 127),Z5216,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2390 126),(R Z5839 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z7769,Z3500,Z3500⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1764,Z5421,Z1764,Z1764⟩,⟨(R u116 Z2649 116),Z6741,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33480 ok33480)
