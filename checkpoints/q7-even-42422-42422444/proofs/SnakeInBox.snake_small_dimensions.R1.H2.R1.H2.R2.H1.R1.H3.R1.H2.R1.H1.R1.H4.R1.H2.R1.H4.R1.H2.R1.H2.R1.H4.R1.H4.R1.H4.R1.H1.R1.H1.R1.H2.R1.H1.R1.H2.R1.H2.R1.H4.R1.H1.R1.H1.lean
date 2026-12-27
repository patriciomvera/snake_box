import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s38463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7674755343157132083220) (lf 90117)) (node (lf 87046201075363972919787536) (lf 126450682888203) (lf 936856486981271620) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 8486421102795223040044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859779) (lf 7231790284410349322248) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 3440993) (lf 6272640667264605274138) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 85766202163224) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1117018059967332406) (lf 1712209) (lf 1712209)) (node (lf 8121032777) (lf 7305676339897124077576) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456905) (lf 102258473893899) (lf 8191210140623480274976) (lf 11879456905)) (node (lf 30239992635415) (lf 1026937269984591896) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161600663) (lf 1026943867054456896) (lf 14161600663) (lf 14161600663)) (node (lf 13651122103079349665842) (lf 8781316788803793485836) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073868947) (lf 1116987273641295883) (lf 8560081975002093977638) (lf 120409073868947)) (node (lf 14161600707) (lf 8043699236229295472668) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 1026937270790029396) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8191291194421656813580) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3547567) (lf 7674566193072293806102) (lf 1138823)) (node (lf 12013854883) (lf 1117004865827602443) (lf 7969930293024530235454) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 1116987273641852972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61029942616135) (lf 7674521149379438624776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 3342703) (lf 7674638252865355120666) (lf 112711552966797)) (node (lf 3154468903) (lf 1035922479140667416) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1116994970222919738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 130857723248810) (lf 972878683709308936) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12013756563) (lf 126450682494987) (lf 8191327234213792120864) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 1117019159478976536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 981901273039798344) (lf 66526426865689) (lf 66526426865689)) (node (lf 974903) (lf 7969687071156861091852) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736280076) (lf 7516635147) (lf 7305793449980110340134) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 8486511165991677591580) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070879) (lf 1035951067114553440) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 6272586620770541846548) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 7674638250666331865110) (lf 4630618117)) (node (lf 3288653861) (lf 119854284357643) (lf 8560289157077627813956) (lf 3288653861)) (node (lf 114912724033677) (lf 125351036977206) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 828750301493461000) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 8781650062872800903194) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 981886979388424216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 8412724206189379584058) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 7674737322161552801800) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848892909928580) (lf 918820090991050763) (lf 855780690384781348) (lf 954848892909928580)) (node (lf 1564735) (lf 954848888547098652) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 1117018059967332424) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956054201) (lf 7453232280287582666764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302559) (lf 1035930178205564986) (lf 8560081977201117233194) (lf 1302559)) (node (lf 12027736546106405347334) (lf 1035922479140749356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123710025212121) (lf 909815093511405600) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293467) (lf 747678904554389524) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3277145) (lf 7674737329858134196246) (lf 1630343)) (node (lf 10994466657705893576714) (lf 125351842578443) (lf 8781695136252470034526) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 112157702848566) (lf 5302214727) (lf 5302214727)) (node (lf 7047274597) (lf 909801896485879816) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187857) (lf 3506559) (lf 7231916398394055458848) (lf 1187857)) (node (lf 11879678096) (lf 116553870278680) (lf 11879678096) (lf 11879678096)) (node (lf 121510330671253) (lf 981896874993221696) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48930482233365) (lf 94562295316491) (lf 999907975236206628) (lf 48930482233365)) (node (lf 1441187619047702576) (lf 954848888547180572) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 1008918474234003532) (lf 1810525) (lf 1810525)) (node (lf 210014640652350) (lf 855785093665898508) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12819095707) (lf 126450682822667) (lf 7674737344151785357360) (lf 12819095707)) (node (lf 48933703852101) (lf 1026915279751872556) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191888) (lf 6493884492663606050824) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424553) (lf 855785094202769428) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 8560262109091584475156) (lf 155659)) (node (lf 1008894837821505680) (lf 136347495497739) (lf 972886383511928902) (lf 1008894837821505680)) (node (lf 14698520779) (lf 8265096202707324796972) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 7969660047360073564168) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3391845) (lf 7453232287984164061210) (lf 1155085)) (node (lf 130303739125901) (lf 1026906483658555416) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 981886979388473402) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638249700) (lf 7231916385199915925512) (lf 15638249700) (lf 15638249700))) (node (node (lf 14027202705) (lf 9060286488) (lf 7674728328156437577760) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 1008926169741606936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568621060294) (lf 1035953265466703936) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1859795) (lf 7674521151578461880332) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 4295409675) (lf 891813892429758502) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 9150503880653881835548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 8412724223781565628506) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3211591) (lf 747680004066017302) (lf 1335435)) (node (lf 1017911383730471075) (lf 1026937272333533268) (lf 8560262132181328658494) (lf 1017911383730471075)) (node (lf 100344827939107644646129676) (lf 954865381221548086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 65427854647335) (lf 6125012661583527231496) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7453340374375221149722) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 4295409688) (lf 7449468967) (lf 7449468967)) (node (lf 123159329734800) (lf 8412634134196832010298) (lf 123159329734800) (lf 123159329734800)) (node (lf 1941613) (lf 7305766411889671651336) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 136347495104523) (lf 8781695102167609573408) (lf 46730922074131)) (node (lf 102816351084699) (lf 774704902110019612) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 116555749425224) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023655) (lf 6125039685380314759180) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682651) (lf 102263910039610) (lf 7674737338654227218470) (lf 121506840682651)) (node (lf 125908377182341) (lf 1026906484464451612) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690051153) (lf 1117018059967430756) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211543) (lf 7453178241490100633620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 972878684648833046) (lf 13221568645)) (node (lf 7046832167) (lf 1026943869403299936) (lf 8191327255104513048646) (lf 7046832167)) (node (lf 130305886822541) (lf 112155286896694) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143297191) (lf 7453205256490795139080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3375485) (lf 1044923081459793952) (lf 1433745)) (node (lf 62126769446959) (lf 102262098051096) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1026922977138868282) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 8781541966586139164680) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256524826167014998022) (lf 1008892084880637963) (lf 936845484885409828) (lf 10256524826167014998022)) (node (lf 4362592311) (lf 85769423601692) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287405265141786) (lf 8265096220299510841420) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058410315055288) (lf 7231889365801174908940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375612447) (lf 9060286528) (lf 891813893100847152) (lf 6375612447)) (node (lf 15503843527) (lf 837764093523214380) (lf 15503843527) (lf 15503843527)) (node (lf 141302345490649) (lf 936845487368699952) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440925) (lf 936830091722522644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 7674755344256643710998) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 126452897808486) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 1026937269984591926) (lf 7449731143) (lf 7449731143)) (node (lf 66527500755017) (lf 1044909887320260616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 9060286475) (lf 8781442900588476366880) (lf 5435957261)) (node (lf 3691405331) (lf 126450682888216) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 112157702848576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577312605488510992432) (lf 6124985642184786214924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10330573015638421438472) (lf 918828891043889196) (lf 1044949469739221028) (lf 10330573015638421438472)) (node (lf 1441187618913386528) (lf 1035913683047809052) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869853) (lf 9150611993433217990732) (lf 6241869853) (lf 6241869853)) (node (lf 17249009888) (lf 7674701295563557027852) (lf 17249009888) (lf 17249009888))) (node (node (lf 14966841503) (lf 136348770959424) (lf 8560226095687728234544) (lf 14966841503)) (node (lf 57729259970569) (lf 918828887084433452) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746397715736690848) (lf 7453115184498247565320) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260715) (lf 7453340371076686266388) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 7010456384819777716246) (lf 548883)) (node (lf 123156108116112) (lf 1008918475777507404) (lf 7305793463174249873470) (lf 123156108116112)) (node (lf 1679437) (lf 8412697176895033917484) (lf 1679437) (lf 1679437)) (node (lf 128108474425541) (lf 5903633718300100444168) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 7231889373497756303386) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 94561624227864) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 102262098100282) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960203) (lf 7969786148149640167432) (lf 16040960203) (lf 16040960203))) (node (node (lf 1812127763) (lf 116553869885451) (lf 7969885240535582031904) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1117012562409111576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568620961942) (lf 1117019159478976576) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 991349) (lf 6272586616372495335436) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 119852807667723) (lf 999900283486847014) (lf 18143888236557)) (node (lf 46734412161093) (lf 954848890426392604) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 8486529214475047567450) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 828744804740546580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3342663) (lf 972859988789985302) (lf 1597603)) (node (lf 6912663591) (lf 116557293158484) (lf 8560181070686570725444) (lf 6912663591)) (node (lf 130306155323595) (lf 1035930175722176566) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407277777123) (lf 7231817306008113594376) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 3359091) (lf 7674728324857902694426) (lf 647185)) (node (lf 12819243183) (lf 119852807667736) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 8265096210403906191418) (lf 5704933395) (lf 5704933395)) (node (lf 7315693645) (lf 7305793433487435923464) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981044251920580612) (lf 85765531074571) (lf 891803990382395428) (lf 10182981044251920580612)) (node (lf 102816283967642) (lf 8043555121041219354652) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885013) (lf 1035947767908483144) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 7010483400919983849484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88521223348365) (lf 918836587893719098) (lf 7969930279830390702118) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 837764092583657516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332689952801) (lf 666609718516678668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 6272613642368306118676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3244369) (lf 7969849206241004863510) (lf 1105927)) (node (lf 7046733833) (lf 123154362925152) (lf 7969930299621600002122) (lf 7046733833)) (node (lf 8707854109071898132620) (lf 125351037042742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8781695141208057757862) (lf 8560009900915381501960) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695883) (lf 3473789) (lf 7231871362397781671968) (lf 1695883)) (node (lf 4362477585) (lf 116553870213144) (lf 4362477585) (lf 4362477585)) (node (lf 102762974708232082422267924) (lf 116553870278720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449927727) (lf 7969930263337716285448) (lf 7449927727) (lf 7449927727))) (node (node (lf 86871553228934) (lf 1035913683047514123) (lf 118759604551716) (lf 86871553228934)) (node (lf 105015844126878) (lf 7822257242551085383708) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245066907) (lf 9150539935839179931724) (lf 122610245066907) (lf 122610245066907)) (node (lf 761917) (lf 8560054939110678544396) (lf 761917) (lf 761917))) (node (node (lf 4228112407) (lf 112155286831115) (lf 7674701315354766327856) (lf 4228112407)) (node (lf 57729259987013) (lf 8264979109117012951084) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345490593) (lf 936853183950094398) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178785) (lf 7010510426915794632724) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9195012228) (lf 3162463) (lf 8560289131788860375062) (lf 9195012228)) (node (lf 12550758563) (lf 1117019159478976523) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 1026940568519524406) (lf 14966989007) (lf 14966989007)) (node (lf 62129454227529) (lf 7231871349203642138632) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 85770966892568) (lf 909828290536620064) (lf 3288604689)) (node (lf 12550824099) (lf 981896874993221656) (lf 12550824099) (lf 12550824099)) (node (lf 14564352151) (lf 1035944469373550656) (lf 14564352151) (lf 14564352151)) (node (lf 958547) (lf 7010429357724455305228) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 981879282806915083) (lf 7453250308979743342630) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 954848888547246108) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 8412697198885266473044) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777241) (lf 116557292929096) (lf 882809992917844030) (lf 53328528777241)) (node (lf 57730333745161) (lf 1026915279751938092) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778806339) (lf 5534689829625983565832) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 7305793440084505690132) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 828750302432985110) (lf 1138821)) (node (lf 3422871587) (lf 1026932871938015243) (lf 8560172060188781084734) (lf 3422871587)) (node (lf 51132727140421) (lf 1008900882047959084) (lf 51132727140421) (lf 51132727140421)) (node (lf 127558718603460) (lf 828744803935240200) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 112710479126669) (lf 3539303) (lf 8191120065332397817882) (lf 112710479126669)) (node (lf 3288719403) (lf 954857684640038936) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 1008908577555415098) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040878251) (lf 855785093397463048) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161191059) (lf 123151744958475) (lf 8560199065293870940192) (lf 14161191059)) (node (lf 11584834534455804051498) (lf 1117015860944044056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769429) (lf 1026932871938015304) (lf 66526963769429) (lf 66526963769429)) (node (lf 991351) (lf 7231817308207136849932) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 125353654517814) (lf 7674701309857208188966) (lf 18143888187405)) (node (lf 55531042086981) (lf 8486484144393913319452) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 9150621008329054142554) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 7231871356900223533078) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1117009265149542484) (lf 7969930296323065118788) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 112155286831158) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 8559982879317617229832) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 3408249) (lf 7969930273233320935450) (lf 647179)) (node (lf 16040452267) (lf 102258876825624) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8412697184591615311930) (lf 14295916691) (lf 14295916691)) (node (lf 1941733) (lf 8191237149027105013768) (lf 1941733) (lf 1941733))) (node (node (lf 10537312389) (lf 85766202163211) (lf 1044926379994693668) (lf 10537312389)) (node (lf 4094124061) (lf 837755296490635292) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 123152819290184) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 855760899175383052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489084564) (lf 1008908580441292858) (lf 8560262118987189125158) (lf 990879889489084564)) (node (lf 56629748359235) (lf 954857684640120876) (lf 56629748359235) (lf 56629748359235)) (node (lf 12986944728738600517664) (lf 765696606900404250) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3473749) (lf 7453367393773962166294) (lf 581639)) (node (lf 1333122667527847944) (lf 1117015862219309152) (lf 8560262142076933308496) (lf 1333122667527847944)) (node (lf 5436465227) (lf 954875276826345526) (lf 5436465227) (lf 5436465227)) (node (lf 1908841) (lf 101164196855816) (lf 1908841) (lf 1908841))) (node (node (lf 1433759) (lf 3383707) (lf 8560036935707285307424) (lf 1433759)) (node (lf 11879694508) (lf 126450682822680) (lf 11879694508) (lf 11879694508)) (node (lf 117112149942421) (lf 126450682888256) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407076245678) (lf 8191327221019652587528) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143619768329) (lf 1116978477548142603) (lf 891820483057057828) (lf 18143619768329)) (node (lf 12819218590) (lf 8486340029205837201436) (lf 12819218590) (lf 12819218590)) (node (lf 999920078253867162) (lf 981896876469731404) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1941725) (lf 7453277316283856453644) (lf 1941725) (lf 1941725))) (node (node (lf 10805829783) (lf 119856096297024) (lf 7674728336952530599984) (lf 10805829783)) (node (lf 44535120453641) (lf 918828887084367916) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345441489) (lf 5903588682303826657288) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326241) (lf 8191102047635353419796) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106507) (lf 3318163) (lf 7010483408616565243930) (lf 106507)) (node (lf 26941055131661) (lf 136348770959472) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1026943867054456886) (lf 16040714443) (lf 16040714443)) (node (lf 7047258185) (lf 8191102041038283653128) (lf 7047258185) (lf 7047258185))) (node (node (lf 10805715085) (lf 94567328481304) (lf 1071957877122252832) (lf 10805715085)) (node (lf 12349489300) (lf 112157702848536) (lf 12349489300) (lf 12349489300)) (node (lf 16577667271) (lf 1026940568519524416) (lf 16577667271) (lf 16577667271)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 1026915282369413164) (lf 7305703377987562766374) (lf 102814874558611)) (node (lf 13624713411) (lf 1035913683047874588) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 8412724220483030745172) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 7969903243938975268876) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 123154362794056) (lf 999903583229689918) (lf 53330676293657)) (node (lf 99135754527527676485861384) (lf 7822338316140471222316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7674737328758622568468) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 7969930269934786052116) (lf 155653)) (node (lf 123705863954589) (lf 126453166161992) (lf 999906881764573252) (lf 123705863954589)) (node (lf 13893214411) (lf 918828889500385324) (lf 13893214411) (lf 13893214411)) (node (lf 1859747) (lf 7305577260705321746440) (lf 1859747) (lf 1859747))) (node (node (lf 1269899) (lf 3490145) (lf 828753601236353050) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 85766739034136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412361) (lf 102259413745722) (lf 53331750412361) (lf 53331750412361)) (node (lf 136904835916005) (lf 7969759126551875895304) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940553) (lf 102263909990424) (lf 8560145022098342395936) (lf 14026940553)) (node (lf 34638307581975) (lf 1035944469373550616) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 1035951066443415616) (lf 16577716423) (lf 16577716423)) (node (lf 2023651) (lf 5682272791614206427148) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 102258474139659) (lf 8781442903887011250214) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 8265060165114212745244) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 9150611997831264501844) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8560226075896518934540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3178821) (lf 7969714098252183502870) (lf 1204359)) (node (lf 15235080355) (lf 1117004867103031372) (lf 8191291221909447508030) (lf 15235080355)) (node (lf 100344237589254090412032012) (lf 102258876825654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61029942616103) (lf 7969669054559328321544) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 8191147086930162090010) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 94565516541976) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199888) (lf 7822338323837052616762) (lf 114912791199888) (lf 114912791199888)) (node (lf 130857723052202) (lf 1044936277747367944) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14161240211) (lf 9060614168) (lf 8560262115688654241824) (lf 14161240211)) (node (lf 105015911276715) (lf 136347495825432) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 1008922871206674504) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663780156267462668) (lf 136347495350283) (lf 7674728331454972461094) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 1008892085954936860) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926708908190) (lf 1117015860944175200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 828747003763834900) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7969786155846221561878) (lf 4630683653)) (node (lf 2617548809) (lf 119856096477274) (lf 7969930297422576746566) (lf 2617548809)) (node (lf 121510062301325) (lf 126450682822710) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143526599) (lf 7010483398720960593928) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3539321) (lf 747685501624156192) (lf 1187979)) (node (lf 1450033) (lf 1008908577555300376) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8486511182484352008250) (lf 14698569875) (lf 14698569875)) (node (lf 15906480301) (lf 7969885227341442498568) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 954848888546885643) (lf 882802288551657508) (lf 1237015)) (node (lf 35738356244535) (lf 981870486713974812) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287955625000986) (lf 126451354222664) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 136904835801273) (lf 7674593209172499939340) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 102262098051083) (lf 7453340383171314171946) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 94565516623916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025212113) (lf 96764875374628) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326235) (lf 765693303332306964) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3342681) (lf 7969885235038023893014) (lf 1122313)) (node (lf 10994520702000933650442) (lf 125353654616164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 1117004865827602486) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642343) (lf 936823494652755976) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 3539327) (lf 7674638256163890004000) (lf 1140957193)) (node (lf 1466419) (lf 119852807815192) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 1008918473160097856) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856716849) (lf 5682263784414951669772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945329673) (lf 94567060275244) (lf 1044943972181000228) (lf 48929945329673)) (node (lf 1441187619047702560) (lf 981870486714056732) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755)) (node (lf 210014640521278) (lf 882806691430170636) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966579355) (lf 126453166161984) (lf 7969885249331675054128) (lf 14966579355)) (node (lf 57729796874309) (lf 1035922479140831276) (lf 57729796874309) (lf 57729796874309)) (node (lf 8302034753247350751392) (lf 828739306377019400) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 891813891221798932) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 8560289130689348747284) (lf 286731)) (node (lf 123156108132508) (lf 954875280248963148) (lf 972891881070067792) (lf 123156108132508)) (node (lf 14698537163) (lf 8412670155297269645356) (lf 14698537163) (lf 14698537163)) (node (lf 107598678058756990325784612) (lf 8191020976244990836744) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217805837) (lf 3424613) (lf 8191102050933888303130) (lf 42334217805837)) (node (lf 130304007577741) (lf 1035913683047514136) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1008908577555349562) (lf 62128917192781) (lf 62128917192781)) (node (lf 16644907238) (lf 7305703361494888349704) (lf 16644907238) (lf 16644907238))) (node (node (lf 1204243) (lf 112159246352408) (lf 7969876233336327274528) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1026940568519524376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999917878626533526) (lf 125351842578496) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1859763) (lf 7969669056758351577100) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 9060286518) (lf 909828290939273254) (lf 8043618172539877081226)) (node (lf 1613893) (lf 8043735265026314502172) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 675621310382129172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3227975) (lf 792716001010810902) (lf 1597579)) (node (lf 6778363941) (lf 1026937269984591883) (lf 7674737355146901635140) (lf 6778363941)) (node (lf 100344827939109294114897932) (lf 981886979388424246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563847118798886) (lf 6272586614173472079880) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7674701303260138422298) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 4832280600) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 918836586081779770) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 7674701293364533772296) (lf 7584194661) (lf 7584194661))) (node (node (lf 46731190542357) (lf 136348770959384) (lf 792724797103849508) (lf 46731190542357)) (node (lf 104466155454634) (lf 774704902646890524) (lf 104466155454634) (lf 104466155454634)) (node (lf 12691792317210304249880) (lf 1117009263874179144) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 102263641669690) (lf 7969885243834116915238) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 9150611967044938924060) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332690051105) (lf 1117019159479058534) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 999900282413105174) (lf 10000375941)) (node (lf 7046750217) (lf 1026943867054456843) (lf 8560262136579375169606) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 116553870278710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805189808295) (lf 7674566185375712411656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 3391869) (lf 6494001599448057430048) (lf 1695889)) (node (lf 4362477613) (lf 1116994970222805016) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 9150611983537613340730) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211023) (lf 7674755336560062316552) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256632912558071889926) (lf 1008892087766876188) (lf 972874282441244708) (lf 10256632912558071889926)) (node (lf 4228341815) (lf 837755296893321244) (lf 4228341815) (lf 4228341815)) (node (lf 122610379350219) (lf 8412670172889455689804) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531562716496056) (lf 7453250294686092181516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2080595991) (lf 4832362507) (lf 1044936280431722544) (lf 2080595991)) (node (lf 1035941177349128326) (lf 7527109346167288709164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179297) (lf 1044931878425788464) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473693) (lf 999880487445233684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79174032212100) (lf 3473755) (lf 7969930271034297679894) (lf 79174032212100)) (node (lf 12550774955) (lf 126451354222603) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 1035944469373550646) (lf 7449862223) (lf 7449862223)) (node (lf 8121032807) (lf 6494001586253917896712) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731785) (lf 123154362793995) (lf 855785095008075808) (lf 2214731785)) (node (lf 1532083) (lf 7516782616) (lf 1532083) (lf 1532083)) (node (lf 990910679573102740) (lf 981901273039798336) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488242360368) (lf 6272559594774731063308) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269787) (lf 918828887084204043) (lf 1044957166320730148) (lf 1269787)) (node (lf 1597507) (lf 85769423683612) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 9150621000632472748108) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7969849200743446724620) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 112155286896647) (lf 8191327243009885143088) (lf 1318945)) (node (lf 57730333810761) (lf 954857684640268332) (lf 57730333810761) (lf 57730333810761)) (node (lf 9445746396616225063072) (lf 7674476113383164837896) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 7674701299961603538964) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8191048005539336503318) (lf 548899)) (node (lf 2617548835) (lf 1008918473160097803) (lf 7674728344649111994430) (lf 2617548835)) (node (lf 44535388921925) (lf 8486484153190006341676) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307766132933) (lf 675614713312362504) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017453136196747268) (lf 3424615) (lf 7453250302382673575962) (lf 81000834017453136196747268)) (node (lf 129753983303820) (lf 837764092583575576) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553310987325458780586000) (lf 1116994970222854202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040960171) (lf 8191147077034557440008) (lf 16040960171) (lf 16040960171))) (node (node (lf 10134659219) (lf 119855827861528) (lf 8191246169420499304480) (lf 10134659219)) (node (lf 2031801) (lf 1026943867054456856) (lf 2031801) (lf 2031801)) (node (lf 1108007568218308758) (lf 136347495825472) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 958565) (lf 6493947545257412608012) (lf 958565) (lf 958565))) (node (node (lf 51129505521691) (lf 119856096297014) (lf 1044936279760633894) (lf 51129505521691)) (node (lf 55530505183301) (lf 9150539909450900865052) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393756454942) (lf 1026940569324912730) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 7010438369321756573716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 116555749425163) (lf 7674755369545411149892) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 102262098051126) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608643271) (lf 7305604282303086018568) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 90119) (lf 3391859) (lf 8560172040397571784730) (lf 90119)) (node (lf 16040468655) (lf 123151745204248) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 8412670162993851039802) (lf 1745107) (lf 1745107)) (node (lf 7315693613) (lf 7453367386077380771848) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 85771235541020) (lf 936839987327189028) (lf 10537312403)) (node (lf 855786745484361882) (lf 8412490002516081475612) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 119854284357704) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988130267224) (lf 7453205258689818394636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682645) (lf 954865381221548043) (lf 8191291208715307974694) (lf 121506840682645)) (node (lf 8412670172895966150788) (lf 94562295398444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332555800609) (lf 792710508083281932) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424537) (lf 6493974571253223391252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73735) (lf 3342673) (lf 8191210135125922136086) (lf 73735)) (node (lf 7046832137) (lf 123152819290123) (lf 8191291228506517274698) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 126450682888246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076843046387410583718) (lf 747672307484622856) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302663) (lf 3506557) (lf 7674593220167616217120) (lf 1302663)) (node (lf 7583834161) (lf 119852807749656) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726246480931749908) (lf 119852807815232) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503521126143398363182) (lf 8191291192222633558024) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 1035913685531148316) (lf 127555697704996) (lf 18143619768341)) (node (lf 12819316910) (lf 8043618171436002656284) (lf 12819316910) (lf 12819316910)) (node (lf 122610245001371) (lf 8265123241897275113548) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711431637323710524) (lf 8781415867995595816972) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375596055) (lf 116553870213131) (lf 7969849220534656024624) (lf 6375596055)) (node (lf 40136939708425) (lf 8412553061706957799468) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961617) (lf 1044939575007182910) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 7305658332095684329492) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9664798854) (lf 3211615) (lf 6125039693076896153626) (lf 9664798854)) (node (lf 6862972516324592599178) (lf 1117019160754192486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1035947767908483126) (lf 16040730831) (lf 16040730831)) (node (lf 7584161893) (lf 7305658325498614562824) (lf 7584161893) (lf 7584161893))) (node (node (lf 5436088337) (lf 85763786211339) (lf 936849888300892192) (lf 5436088337)) (node (lf 12550824083) (lf 1008918473160097816) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 116555749425216) (lf 14967054535) (lf 14967054535)) (node (lf 958515) (lf 7231790286609372577804) (lf 958515) (lf 958515))) (node (node (lf 85232590957989897410068490) (lf 1008900883591462956) (lf 8191120071929467584550) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 981870486714122268) (lf 5570617411) (lf 5570617411)) (node (lf 6241820701) (lf 8486484175180238897236) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 7969876222341210996748) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 116553870278667) (lf 891817192172601406) (lf 35736342732817)) (node (lf 99135754527527676485877828) (lf 1035922479140896812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7453367392674450538516) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 7010483406417541988374) (lf 1204357)) (node (lf 6644097059) (lf 1035940071326973963) (lf 7674737351848366751806) (lf 6644097059)) (node (lf 44535388872717) (lf 1026915280557473836) (lf 44535388872717) (lf 44535388872717)) (node (lf 129757741859012) (lf 7010438362724686807048) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 112711552868493) (lf 3342701) (lf 8560054946807259938842) (lf 112711552868493)) (node (lf 3288719399) (lf 981879282806915096) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1026922976333332538) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040681643) (lf 882806691161735176) (lf 16040681643) (lf 16040681643))) (node (node (lf 10403111059) (lf 125353386082328) (lf 7969930276531855818784) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 125351842578456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287332377) (lf 1035940071326974024) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 126450682740747) (lf 7969849215037097885734) (lf 33537319477269)) (node (lf 97926090784102505085681668) (lf 981870488190664732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321423) (lf 1117012562409291866) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 8191029990041315360788) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7674593214670058078230) (lf 4630585349)) (node (lf 126455045701766) (lf 1008926169741606923) (lf 8191291225207982391364) (lf 126455045701766)) (node (lf 121509793849485) (lf 116553870213174) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777063) (lf 720650709586149384) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3424633) (lf 8191291202118238208026) (lf 385055)) (node (lf 12819226791) (lf 102259413696536) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 8486484160886587736122) (lf 1794259) (lf 1794259)) (node (lf 1941709) (lf 8560172030501967134728) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670533) (lf 85771235622940) (lf 855777391849848868) (lf 117108525670533)) (node (lf 4362575917) (lf 85766202376220) (lf 4362575917) (lf 4362575917)) (node (lf 52233044189211) (lf 1117015860944044104) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775325369) (lf 936825693676011532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990879889489084556) (lf 1026922976333217803) (lf 8560289140584953397286) (lf 990879889489084556)) (node (lf 56630151028807) (lf 981879282806997036) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944728738600452128) (lf 909811794976522266) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 7674566191972782178324) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3490133) (lf 7674728322658879438870) (lf 1122439)) (node (lf 1333122667527831560) (lf 1035953265466703883) (lf 8781623070961850581072) (lf 1333122667527831560)) (node (lf 5436465223) (lf 981896874993221686) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243941) (lf 855758700152127496) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695903) (lf 3408255) (lf 8191120068630932701216) (lf 1695903)) (node (lf 97318457409680) (lf 7516717080) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237829) (lf 7516782656) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946257) (lf 8560262102494514708488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48930482233367) (lf 1116978478823964700) (lf 936856480001851428) (lf 48930482233367)) (node (lf 105015844126878) (lf 837755300114546716) (lf 105015844126878) (lf 105015844126878)) (node (lf 999920078253801626) (lf 9150566957436944203852) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17181802716) (lf 7969786150348663422988) (lf 17181802716) (lf 17181802716))) (node (node (lf 12819112095) (lf 123151745286155) (lf 7969876242132420296752) (lf 12819112095)) (node (lf 57730333745223) (lf 954857684640202796) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709622460577) (lf 630578717038575624) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 6494019607249497178132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 221195) (lf 3342687) (lf 7674566195271317061658) (lf 221195)) (node (lf 24741897609229) (lf 774704900767711256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1035951066443415606) (lf 14966972615) (lf 14966972615)) (node (lf 66528037642313) (lf 8560036922513145774088) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456909) (lf 9060139032) (lf 7453340377673756033056) (lf 11879456909)) (node (lf 1458324) (lf 1117004865827602456) (lf 1458324) (lf 1458324)) (node (lf 14564253847) (lf 1035947767908483136) (lf 14564253847) (lf 14564253847)) (node (lf 811091) (lf 7969660049559096819724) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 1035922479140667403) (lf 7674638259462424887334) (lf 120407060603027)) (node (lf 14161584323) (lf 85769423749148) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 8486511196778003169364) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 125353386082376) (lf 1044939579503476798) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 8043699245025388494892) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 6493920521460625080328) (lf 1892579) (lf 1892579)) (node (lf 3359031) (lf 7969885233938512265236) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8560226080294565445652) (lf 286725)) (node (lf 123705863938193) (lf 9060614216) (lf 1071964475802632260) (lf 123705863938193)) (node (lf 120410282221763) (lf 9150503889449974857772) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876069) (lf 7453151213295266594824) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3514795) (lf 7010510430214329516058) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 954848888546885656) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192783) (lf 918836583665762362) (lf 62128917192783) (lf 62128917192783)) (node (lf 136355080093924) (lf 828759097586614280) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879587985) (lf 9060220952) (lf 8781505950983259668512) (lf 11879587985)) (node (lf 65425170161703) (lf 116555749425176) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 123152819290176) (lf 14966907031) (lf 14966907031)) (node (lf 2023635) (lf 7231799293808627335180) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 102263909990454) (lf 855785095410728998) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 8412634117704157593628) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 1035944470044786772) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8781587004781436207116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3195205) (lf 8191075027137100775446) (lf 1597575)) (node (lf 12013887651) (lf 981901273039798283) (lf 8560226103384309628990) (lf 12013887651)) (node (lf 100344827885064449117683724) (lf 102259413696566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 57731273252903) (lf 8559964864919107715080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 936849887898239002) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1116987273641295896) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 8043699252721969889338) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 129757540335786) (lf 1071957875511640072) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7748434236364146507923) (lf 7516389387) (lf 8781623044573571514400) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 774704901438930972) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287234073) (lf 1026937269984591944) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130791) (lf 8559982881516640485388) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 102258876825607) (lf 7969876236634862157862) (lf 88521223397525)) (node (lf 117111747289221) (lf 9150593952646429409308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 1035953266137808996) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7010456383720266088468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 855785094336987158) (lf 9463472261)) (node (lf 7046750245) (lf 1117012562409111563) (lf 8191291226307494019142) (lf 7046750245)) (node (lf 130306155323533) (lf 7516717110) (lf 130306155323533) (lf 130306155323533)) (node (lf 127008828350631) (lf 7231844327605877866504) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3187075) (lf 792721498568949792) (lf 1187975)) (node (lf 3288719405) (lf 1026922976333217816) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 1008908578629353530) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 981870486713761803) (lf 891809487940616228) (lf 30238650343447)) (node (lf 4362592315) (lf 1008892084880850972) (lf 4362592315) (lf 4362592315)) (node (lf 12765570287955624935450) (lf 136347495825480) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1153058410315186392) (lf 6494019602851450667020) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214846487) (lf 1116994970222805003) (lf 8191210146121038413866) (lf 2214846487)) (node (lf 13893165251) (lf 1116987273641377836) (lf 13893165251) (lf 13893165251)) (node (lf 123710025212065) (lf 101166881873968) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375389) (lf 792714901499183124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 8191246163922941165590) (lf 1677860873)) (node (lf 11745468587) (lf 1117018059967332363) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 981901273039798326) (lf 7449731147) (lf 7449731147)) (node (lf 62129454243913) (lf 972852292208590856) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 9059893259) (lf 7969786161343779700768) (lf 2214731789)) (node (lf 3959873587) (lf 123151745351704) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217428) (lf 1026932871938015296) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233353) (lf 94562832187403) (lf 972891874627551268) (lf 48930482233353)) (node (lf 11806208975238779502624) (lf 1008892084880932892) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6241869909) (lf 8486529206778466173004) (lf 6241869909) (lf 6241869909)) (node (lf 210014103650366) (lf 909828289194442764) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12819095703) (lf 7516717067) (lf 8191246178216592326704) (lf 12819095703)) (node (lf 44535120437257) (lf 94565516705836) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005191840) (lf 7231754255613330292744) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 936849887495585812) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 5903651740395191353366) (lf 548875)) (node (lf 1008894837821505680) (lf 954875276826345483) (lf 999913478834339920) (lf 1008894837821505680)) (node (lf 14698504387) (lf 954857686519414828) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076773038304034852) (lf 8559955857719852957704) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 6494019610548032061466) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 85769423388696) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843418129) (lf 1026922976333267002) (lf 62127843418129) (lf 62127843418129)) (node (lf 16644907236) (lf 7453277314084833198088) (lf 16644907236) (lf 16644907236))) (node (node (lf 1543675923) (lf 112155286503435) (lf 8191237162221244547104) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1035947767908483096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621060246) (lf 1117018059967332416) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1728691) (lf 5903651734897633214476) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 9328721974) (lf 936849888703545382) (lf 1286173)) (node (lf 55530236715075) (lf 8265096193911231774748) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338139) (lf 1008926170815397978) (lf 6510338139) (lf 6510338139)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3260743) (lf 855766396733521942) (lf 1335443)) (node (lf 6778298373) (lf 1035944471588290644) (lf 7969885260326791331908) (lf 6778298373)) (node (lf 114912724082885) (lf 1008908577555300406) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214755541699262988326) (lf 6493947543058389352456) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139275) (lf 3506545) (lf 8191210137324945391642) (lf 139275)) (node (lf 11879702699) (lf 112155286749208) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 9150503897146556252218) (lf 6107603027) (lf 6107603027)) (node (lf 7584194637) (lf 7969849198544423469064) (lf 7584194637) (lf 7584194637))) (node (node (lf 46730922074117) (lf 774704900767711243) (lf 101166210138148) (lf 46730922074117)) (node (lf 104466155454618) (lf 7527046286976412385308) (lf 104466155454618) (lf 104466155454618)) (node (lf 12691900407449987383320) (lf 1008926169741606984) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164312) (lf 6493974566855176880140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230805) (lf 102263910105146) (lf 8191246172719034187814) (lf 121506572230805)) (node (lf 954875284410613892) (lf 1035913683719208988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332690018385) (lf 666607519493423112) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7969687075554907602964) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1044936278686892054) (lf 13221601413)) (node (lf 3288637449) (lf 1035951068658057312) (lf 8560289158177139441734) (lf 3288637449)) (node (lf 8117504253868195217548) (lf 119852807815222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266394310) (lf 7969714090555602108424) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302667) (lf 3416479) (lf 828753601639006240) (lf 1302667)) (node (lf 7583703085) (lf 4832362520) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 9150620990736868098106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210991) (lf 7969903241739952013320) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256632915856673923078) (lf 1026906486276390940) (lf 1044931877552914468) (lf 10256632915856673923078)) (node (lf 4228309039) (lf 837755297430192156) (lf 4228309039) (lf 4228309039)) (node (lf 122610379350171) (lf 8486457149184428113996) (lf 122610379350171) (lf 122610379350171)) (node (lf 893021) (lf 7969759128750899150860) (lf 893021) (lf 893021))) (node (node (lf 4228112411) (lf 9328721984) (lf 7231979457584931782704) (lf 4228112411)) (node (lf 44535120453701) (lf 7822257251347178405932) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490641) (lf 104465953628222) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 8560226081394077073430) (lf 79174032212100)) (node (lf 11745452195) (lf 126453166243942) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 116555749425206) (lf 14027448523) (lf 14027448523)) (node (lf 7047274569) (lf 828753600028393480) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288473609) (lf 126452897726475) (lf 882806692772347936) (lf 3288473609)) (node (lf 1466531) (lf 136347495497752) (lf 1466531) (lf 1466531)) (node (lf 14967054547) (lf 1008922871206674496) (lf 14967054547) (lf 14967054547)) (node (lf 13577312604388730732592) (lf 6493920523659648335884) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 954857684640038923) (lf 828755801064947750) (lf 50031738724379)) (node (lf 4765294659) (lf 1116978477548437532) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 1117004865827897420) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 8191210129628363997196) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 112159246352456) (lf 8560262124484747264048) (lf 35736342749213)) (node (lf 48933703852041) (lf 981879282807144492) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 7969849205141493235732) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 6125039690877872898070) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026932871938015239) (lf 7969876249829001691198) (lf 2885984291)) (node (lf 44535388921869) (lf 981879284283686956) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062977070778040516) (lf 6124994647185017716744) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 95117487743109) (lf 3457383) (lf 7674611231267590848538) (lf 95117487743109)) (node (lf 129754184654988) (lf 94562295316504) (lf 129754184654988) (lf 129754184654988)) (node (lf 101553901283135817486237712) (lf 918836583665827898) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906463915) (lf 8560081958509419560968) (lf 15906463915) (lf 15906463915))) (node (node (lf 10403094675) (lf 119856096296984) (lf 8560181050895361425440) (lf 10403094675)) (node (lf 1531963) (lf 1035951066443415576) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 954875276826345544) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 828747003226963980) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 123154362794038) (lf 1071957877524906022) (lf 15944730714125)) (node (lf 55531042054213) (lf 8265123215508996046876) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 9150612001129799385178) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 7305586274501646270484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3424585) (lf 828753600967917590) (lf 872488965)) (node (lf 127005338427555) (lf 1117009264881107028) (lf 7969903274725300846660) (lf 127005338427555)) (node (lf 121509793849541) (lf 1116994970222805046) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608643239) (lf 7453178234893030866952) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 253963) (lf 3252619) (lf 7674755346455666966554) (lf 253963)) (node (lf 11745452199) (lf 125351036895256) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 954865383100809274) (lf 14698586323) (lf 14698586323)) (node (lf 7315497005) (lf 7674728314962298044424) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 837755296490422283) (lf 972868784883023908) (lf 117108525670547)) (node (lf 4362575931) (lf 8486276978811053899804) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 1026943867054456904) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956300009) (lf 7969714092754625363980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 8560226090190170095654) (lf 121506840682637)) (node (lf 1026937276964839556) (lf 94562832269356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 53332287299617) (lf 909808496441638932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490073) (lf 828750302298767380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3391829) (lf 8560145016600784257046) (lf 188423)) (node (lf 1333122667527847972) (lf 1117015861950873696) (lf 8560226109981379395658) (lf 1333122667527847972)) (node (lf 8707854109071898083468) (lf 7516782646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266164902) (lf 765686706262540296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433735) (lf 3539325) (lf 7969741125347505913888) (lf 1433735)) (node (lf 62126769446929) (lf 123151745286168) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400518164) (lf 123151745351744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040911055) (lf 8560226073697495678984) (lf 16040911055) (lf 16040911055))) (node (node (lf 13745439023113) (lf 85770967580700) (lf 936853181466918948) (lf 13745439023113)) (node (lf 12819316894) (lf 8264979100320919928860) (lf 12819316894) (lf 12819316894)) (node (lf 120410684874907) (lf 8412697194487219961932) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105581) (lf 7010555458514021908492) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 116557561364544) (lf 8560145030894435418160) (lf 6375858207)) (node (lf 48933703852103) (lf 837764096207568940) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961569) (lf 5460866824533992112136) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244321) (lf 7674593213570546450452) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9664798852) (lf 3244383) (lf 6272613645666841002010) (lf 9664798852)) (node (lf 1417261) (lf 136348502524016) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 119854284357686) (lf 13893198023) (lf 13893198023)) (node (lf 66527500738633) (lf 7674593206973476683784) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 85771235328024) (lf 972878685319921696) (lf 5436219409)) (node (lf 12416606357) (lf 1026932871938015256) (lf 12416606357) (lf 12416606357)) (node (lf 16577716441) (lf 1117009263874179136) (lf 16577716441) (lf 16577716441)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 1008900880973791243) (lf 828759099599880230) (lf 102815008792731)) (node (lf 6644359235) (lf 1008892084880998428) (lf 6644359235) (lf 6644359235)) (node (lf 6241755165) (lf 981901274516242516) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 119855827861576) (lf 936853188446388286) (lf 53330676293661)) (node (lf 99135754527523827993837576) (lf 94565516771372) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876195) (lf 5903624711100845686792) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 7674728321559367811092) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 7231844335302459260950) (lf 1335429)) (node (lf 3422904355) (lf 112159246647372) (lf 7969885257028256448574) (lf 3422904355)) (node (lf 51132458639373) (lf 9150611975841031946284) (lf 51132458639373) (lf 51132458639373)) (node (lf 129757943210180) (lf 7231799291609604079624) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 95118293049477) (lf 3285391) (lf 8781415875692177211418) (lf 95118293049477)) (node (lf 4228259887) (lf 1008900880973791256) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1035930175722291258) (lf 123709085556881) (lf 123709085556881)) (node (lf 15235375275) (lf 891813890416492552) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013723795) (lf 125351036649483) (lf 8560226086891635212320) (lf 12013723795)) (node (lf 11584834534455803985946) (lf 1117018059967332376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865737) (lf 112157702848584) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 126453166161974) (lf 8191210143922015158310) (lf 85835946946058649289785356)) (node (lf 117111747289283) (lf 9150566931048665137180) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321375) (lf 1026943867859796064) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 8559964871516177481748) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7969741119849947774998) (lf 1409392645)) (node (lf 126455515504774) (lf 1026940568519524363) (lf 8560226106682844512324) (lf 126455515504774)) (node (lf 121510062301381) (lf 119852807749686) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805324288199) (lf 6125039683181291503624) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 3449251) (lf 8560226083593100328986) (lf 647199)) (node (lf 16040452263) (lf 918836583665713176) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 981886980865081402) (lf 1728707) (lf 1728707)) (node (lf 1941677) (lf 8781532959386884407304) (lf 1941677) (lf 1941677))) (node (node (lf 14295474325) (lf 85770967253020) (lf 1044928579017981988) (lf 14295474325)) (node (lf 4362575901) (lf 85766739247132) (lf 4362575901) (lf 4362575901)) (node (lf 52232909905995) (lf 1035953265466703944) (lf 52232909905995) (lf 52232909905995)) (node (lf 141303956185305) (lf 1044912086343516172) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990878240020267148) (lf 1026922978950807610) (lf 8781650069469870669862) (lf 990878240020267148)) (node (lf 12027628456416746422278) (lf 1008900880973873196) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 12986944728738332016672) (lf 936833392740794394) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3539285) (lf 7969876227838769135638) (lf 1237127)) (node (lf 1400875) (lf 1035953267949748324) (lf 8560289163674697580624) (lf 1400875)) (node (lf 6376005711) (lf 1008918473160097846) (lf 6376005711) (lf 6376005711)) (node (lf 66527500755045) (lf 882780298319003656) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 3441023) (lf 828759099197227040) (lf 1695919)) (node (lf 97318457409680) (lf 136347495432216) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237781) (lf 136347495497792) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 8781623031379431981064) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346057) (lf 94561624227851) (lf 936857579513495588) (lf 48929945346057)) (node (lf 35738356260913) (lf 85766739329052) (lf 35738356260913) (lf 35738356260913)) (node (lf 990912328639266970) (lf 8412724216084984234060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 7449862207) (lf 8191147079233580695564) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966595743) (lf 125351036977163) (lf 8191237171017337569328) (lf 14966595743)) (node (lf 48933166964745) (lf 981879282807078956) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345441441) (lf 6124949611188743929864) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 7010555462912068419604) (lf 3260711) (lf 3260711)))) (node (node (node (lf 352267) (lf 3375457) (lf 8191075029336124031002) (lf 352267)) (node (lf 26941055082509) (lf 85765531074584) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 123152819290166) (lf 16040714439) (lf 16040714439)) (node (lf 8121098345) (lf 6494019600652427411464) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940557) (lf 3624075275) (lf 7674701306558673305632) (lf 14026940557)) (node (lf 1507476) (lf 981901273039798296) (lf 1507476) (lf 1507476)) (node (lf 14967005383) (lf 119854284357696) (lf 14967005383) (lf 14967005383)) (node (lf 811059) (lf 8191020978444014092300) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 94567060602924) (lf 7969786164642314584102) (lf 120409073885339)) (node (lf 15235326147) (lf 1116978477548503068) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 1008922872280514644) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 87046200935750735069642768) (lf 125353654517832) (lf 891820490707484740) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 8265060173910305767468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 8191327227616722354196) (lf 548869)) (node (lf 88521290514576) (lf 136348502523976) (lf 936857586492899398) (lf 88521290514576)) (node (lf 13758980291) (lf 8043735273822407524396) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 7674512142180183867400) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1663115) (lf 3539297) (lf 7305658335394219212826) (lf 1663115)) (node (lf 97318390292621) (lf 981870486713761816) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 954865381221597242) (lf 53331750395977) (lf 53331750395977)) (node (lf 136355080093924) (lf 7010555456314998652936) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14027071633) (lf 4295163915) (lf 7305793446681575456800) (lf 14027071633)) (node (lf 65424633159703) (lf 1117009263874179096) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716375) (lf 1117015860944044096) (lf 16577716375) (lf 16577716375)) (node (lf 2023603) (lf 7453160222693544607756) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 9060220982) (lf 882806693175001126) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 918820093407363100) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 9150621005030519259220) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 8781650055176219508748) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3162439) (lf 8560009908611962896406) (lf 1204363)) (node (lf 15235113123) (lf 1008922873824018516) (lf 8191327250706466537534) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 918836583665713206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61029808136231) (lf 5903651732698609958920) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 999900282681540634) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 102258474139672) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751184) (lf 8265060181606887161914) (lf 123159329751184) (lf 123159329751184)) (node (lf 130857051963562) (lf 7231979435594699227144) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1220629) (lf 136348502523928) (lf 8560289137286418513952) (lf 1220629)) (node (lf 105015911211163) (lf 6862963500321660567580) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 1035944469373550664) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 8781343810401557757964) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397517) (lf 102258876825611) (lf 8191237165519779430438) (lf 88521223397517)) (node (lf 125907840311429) (lf 8486529180390187106332) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690051161) (lf 9150621013826612281444) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162391) (lf 7305604288900155785236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 936849887629803542) (lf 10000343173)) (node (lf 3288653833) (lf 1117012563684425818) (lf 8560226107782356140102) (lf 3288653833)) (node (lf 121509793800333) (lf 136347495432246) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805726941383) (lf 7305631303900850290696) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 3219847) (lf 855771894291660832) (lf 1302673)) (node (lf 4362477615) (lf 1035930175722176536) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 9150593969139103825978) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211047) (lf 8560181037701221892104) (lf 7584211047) (lf 7584211047))) (node (node (lf 84022336846697872777953286) (lf 981870490002604060) (lf 909823886718533668) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 1026906483658768412) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765561280206010400794) (lf 8043735291414593568844) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186360) (lf 7010528436916257636364) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228128799) (lf 1116994971498381370) (lf 855785096081817648) (lf 4228128799)) (node (lf 15503777987) (lf 837764092986343468) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179345) (lf 855780694075883568) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391773) (lf 855765297221894164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899151881) (lf 3391835) (lf 8560181045397803286550) (lf 4899151881)) (node (lf 102815948431523) (lf 1117018061242564708) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1008922871206674486) (lf 6375989319) (lf 6375989319)) (node (lf 7584161895) (lf 999873890375467016) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473613) (lf 9060139019) (lf 8560081971703559094304) (lf 3288473613)) (node (lf 3691405347) (lf 125351037042712) (lf 3691405347) (lf 3691405347)) (node (lf 972894631594852500) (lf 1035940071326974016) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510992464) (lf 666609713080860684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573015638421454856) (lf 94567328710700) (lf 999913472794427428) (lf 10330573015638421454856)) (node (lf 1441187619047604256) (lf 1026906483658850332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869901) (lf 1026932872743518284) (lf 6241869901) (lf 6241869901)) (node (lf 17249018081) (lf 7453340366678639755276) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 136347495432203) (lf 7969930285327948841008) (lf 14966579351)) (node (lf 48933166948361) (lf 1116987273641459756) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397716005126304) (lf 7305541231908302716936) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 972878684514615316) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 828747003898052630) (lf 286739)) (node (lf 123156108132496) (lf 981896874993221643) (lf 1071971072872398928) (lf 123156108132496)) (node (lf 8043708269824413548682) (lf 8265123224305089069100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307766132963) (lf 8781316786604770230280) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 7010528444612839030810) (lf 81000833945388945089052676)) (node (lf 129754184655018) (lf 1116978477548142616) (lf 129754184655018) (lf 129754184655018)) (node (lf 62128917192777) (lf 1035930175722225722) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040960227) (lf 7674638242969750470664) (lf 16040960227) (lf 16040960227))) (node (node (lf 1812111379) (lf 116557292929048) (lf 7674737335355692335136) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 119854284357656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004269683425430) (lf 126451354222656) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 135255098540210) (lf 6125012663782550487052) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236565) (lf 116553870131211) (lf 972878685722574886) (lf 18143888236565)) (node (lf 55531042021443) (lf 8412670146501176623132) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338079) (lf 9150593986731289870426) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 6493929535256949604372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3293511) (lf 882787994900398102) (lf 1597587)) (node (lf 1368103) (lf 1035944469373550603) (lf 8191246189211708604484) (lf 1368103)) (node (lf 121510062301387) (lf 1026922976333217846) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118569510) (lf 828747002958528520) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 253969) (lf 3539313) (lf 7453367395972985421850) (lf 253969)) (node (lf 11879702695) (lf 116553870131224) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 8043735281518988918842) (lf 5704933443) (lf 5704933443)) (node (lf 7584194605) (lf 8560145008904202862600) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980732527781374738436) (lf 774704907143184412) (lf 855775192826560548) (lf 83418980732527781374738436)) (node (lf 104466155389082) (lf 7822194192156302082076) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272277) (lf 1026940568519524424) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583272) (lf 828750301761896460) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506572230797) (lf 918836583665713163) (lf 8560181054193896308774) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 9150620974244193681436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018337) (lf 936823497136144392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 6125039689778361270292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 7674701301061115166742) (lf 13221666949)) (node (lf 7046832165) (lf 1035951066443415563) (lf 8781650087062056714310) (lf 7046832165)) (node (lf 8707800064226900869260) (lf 123151745351734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870068535266394278) (lf 8191075019440519381000) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433739) (lf 3441021) (lf 7010510433512864399392) (lf 1433739)) (node (lf 62126769446957) (lf 112155286831128) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 112155286896704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927759) (lf 8560199052099731406856) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256632915856606773254) (lf 1035913685262712860) (lf 104465953177636) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 7527109337371195686940) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 954875278705459276) (lf 122610245066955) (lf 122610245066955)) (node (lf 892989) (lf 8191120057635816423436) (lf 892989) (lf 892989))) (node (node (lf 6375596059) (lf 112159246352448) (lf 7453340386469849055280) (lf 6375596059)) (node (lf 48933166964805) (lf 8043618180232095678508) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025113761) (lf 909831586185822270) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3539291) (lf 8560262110191096102934) (lf 79174032212100)) (node (lf 12550791339) (lf 1117019160485757030) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 1008926169741606966) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642341) (lf 7010510420318724866056) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957257) (lf 9060614155) (lf 891813892027105312) (lf 5435957257)) (node (lf 1466515) (lf 954875276826345496) (lf 1466515) (lf 1466515)) (node (lf 14564352199) (lf 1026937269984591936) (lf 14564352199) (lf 14564352199)) (node (lf 974965) (lf 828743704692031500) (lf 974965) (lf 974965))) (node (node (lf 85231410240267290920763402) (lf 981879282806915079) (lf 7010528451209908797478) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 918820090991411228) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 8265123246295321624660) (lf 6510321693) (lf 6510321693)) (node (lf 3252619) (lf 8560145011103226118156) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 112155286896651) (lf 8781623053369664536624) (lf 35736342732825)) (node (lf 57729796874249) (lf 1008900880974020652) (lf 57729796874249) (lf 57729796874249)) (node (lf 6913040483) (lf 8559919828922833928200) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 8560145015501272629268) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 6493974572352735019030) (lf 1106053)) (node (lf 2886000675) (lf 1026932874287022156) (lf 8191237178713918963774) (lf 2886000675)) (node (lf 42336231399437) (lf 9150566939844758159404) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757943210210) (lf 6493929528659879837704) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 95118293082253) (lf 3506535) (lf 7969759136447480545306) (lf 95118293082253)) (node (lf 1433647) (lf 94562832187416) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 981886979388538938) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040878283) (lf 8781442887394336833544) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013707411) (lf 123154362794008) (lf 7969903254934091546656) (lf 12013707411)) (node (lf 34638576050203) (lf 123152819290136) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 1008918473160097864) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 7010456379322219577356) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 123151745204235) (lf 7305766428382346068006) (lf 51129237069845)) (node (lf 55530236715013) (lf 8412697168098940895260) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025195727) (lf 1035947768579670106) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 7010510428015306260502) (lf 1409359877)) (node (lf 95668720124038) (lf 1117009263874179083) (lf 8560199085085080240196) (lf 95668720124038)) (node (lf 130305886871749) (lf 4832362550) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726957799) (lf 7674539163777948139528) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 3375481) (lf 7969903251635556663322) (lf 385035)) (node (lf 12819226795) (lf 7516635160) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8265123232001670463546) (lf 14295916739) (lf 14295916739)) (node (lf 13429734148748914294828) (lf 7969876220142187741192) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14295408787) (lf 837755301926486044) (lf 999890383049900068) (lf 14295408787)) (node (lf 4094124077) (lf 774704905331245084) (lf 4094124077) (lf 4094124077)) (node (lf 136354476007636) (lf 1035951066443415624) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956299961) (lf 8781370831999322030092) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 720662262378037388) (lf 981886982677020730) (lf 8191327237512327004198) (lf 720662262378037388)) (node (lf 1630279) (lf 918828887084285996) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 909809595953266710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 7010483405318030360596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3424597) (lf 7305793441184017317910) (lf 319495)) (node (lf 1333122666856742920) (lf 1117015860944044043) (lf 8191327260602071187536) (lf 1333122666856742920)) (node (lf 1695823) (lf 136347495497782) (lf 1695823) (lf 1695823)) (node (lf 9076870067985174806694) (lf 792708304429416456) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 3359103) (lf 8191102054232423186464) (lf 1695879)) (node (lf 97318457409680) (lf 125351036977176) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 125351037042752) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 8781587002582412951560) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 85769423388683) (lf 1044939574134423588) (lf 48929945346069)) (node (lf 105015844126878) (lf 8412553052910864777244) (lf 105015844126878) (lf 105015844126878)) (node (lf 999920078253867210) (lf 8486484170782192386124) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105565) (lf 7231916387398939181068) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 119852807749643) (lf 7305793455477668479024) (lf 10805829787)) (node (lf 57729796874311) (lf 94562832351276) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890896033) (lf 5682227753418909384712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277089) (lf 7969741118750436147220) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3277151) (lf 828750302701420570) (lf 1138699)) (node (lf 26941055131685) (lf 136347495825419) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1117012562409111606) (lf 14966972619) (lf 14966972619)) (node (lf 8121032805) (lf 7969741112153366380552) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731940489) (lf 94560952975371) (lf 999900283084193824) (lf 9731940489)) (node (lf 1507506) (lf 1035940071326973976) (lf 1507506) (lf 1507506)) (node (lf 14967054487) (lf 1008926169741606976) (lf 14967054487) (lf 14967054487)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 1026915279751708683) (lf 7010555472807673069606) (lf 120407194837147)) (node (lf 13356277955) (lf 1026906483658915868) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 9150566961834990714964) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 7674755338759085572108) (lf 3449251) (lf 3449251))) (node (node (lf 53328528744465) (lf 123151745351687) (lf 972881985465417790) (lf 53328528744465)) (node (lf 99135754527527676485877768) (lf 1116987273641525292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369789635) (lf 666607514057605128) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7969876226739257507860) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 7305631311597431685142) (lf 1597573)) (node (lf 11476983971) (lf 112157702848523) (lf 8560181067388035842110) (lf 11476983971)) (node (lf 59928551661581) (lf 9150620983040286703660) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3309935) (lf 828759098794573850) (lf 112710479093893)) (node (lf 7449485359) (lf 1026915279751708696) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751244) (lf 102262098165818) (lf 123159329751244) (lf 123159329751244)) (node (lf 130857723248842) (lf 936849886690279432) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161207443) (lf 126452897726488) (lf 8781587015776552484896) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 126451354222616) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48933972287513) (lf 1117004865827602504) (lf 48933972287513) (lf 48933972287513)) (node (lf 974951) (lf 7674539165976971395084) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280084) (lf 9060614198) (lf 8560145025396877279270) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 8412724189696705167388) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070927) (lf 9150612004428334268512) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 6125012668180596998164) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7231916392896497319958) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1035947767908483083) (lf 8191327254005001420868) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 123151745286198) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288167) (lf 6493974564656153624584) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 3473785) (lf 8781587012478017601562) (lf 647215)) (node (lf 16040583343) (lf 954865381221548056) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 9150566947541339553850) (lf 1728659) (lf 1728659)) (node (lf 15906676941) (lf 7453376393276635529224) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408773) (lf 85771235688476) (lf 101166881308708) (lf 14295408773)) (node (lf 4094009373) (lf 918820090991263772) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 125351842578504) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956185273) (lf 828753600296828940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489035404) (lf 1035930175722176523) (lf 7010555475006696325162) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 1026915279751790636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944727638820388896) (lf 101165808132128) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277083) (lf 8560009907512451268628) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3178841) (lf 8191237156723686408214) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 125351842578439) (lf 8781695132953935151192) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1026932871938015286) (lf 7449747535) (lf 7449747535)) (node (lf 57731273498697) (lf 891787497707962376) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581133446) (lf 3473791) (lf 7010555469509138186272) (lf 7600842271574581133446)) (node (lf 11879694480) (lf 112155286896664) (lf 11879694480) (lf 11879694480)) (node (lf 119311307415701) (lf 954875276826345536) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 8560289124092278980616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619751945) (lf 837764092583575563) (lf 972886377069330468) (lf 18143619751945)) (node (lf 35738356162593) (lf 918820090991345692) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 8486511192379956658252) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 210014640652382) (lf 8560081960708442816524) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671579287) (lf 125353654517824) (lf 8560172052492199690288) (lf 10671579287)) (node (lf 57729259986953) (lf 1008900880973955116) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345375905) (lf 6272523563778688778248) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 614411) (lf 3408225) (lf 101165404815386) (lf 614411)) (node (lf 90673421238059478307651620) (lf 837755296490422296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 125351842578486) (lf 16040845519) (lf 16040845519)) (node (lf 7584161865) (lf 828755799051681800) (lf 7584161865) (lf 7584161865))) (node (node (lf 10805715081) (lf 102263641554968) (lf 7969849211738563002400) (lf 10805715081)) (node (lf 34638307680295) (lf 1008922871206674456) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005335) (lf 1117012562409111616) (lf 14967005335) (lf 14967005335)) (node (lf 679987) (lf 8559955859918876213260) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 94565516541963) (lf 8191147093527231856678) (lf 120409073901723)) (node (lf 13624729795) (lf 7822338307344378200092) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7969930265536739541004) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919820304) (lf 126452897726536) (lf 909834889216999492) (lf 87046201075363972919820304)) (node (lf 12175202411205714526218) (lf 8412634126500250615852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007331) (lf 7010429355525432049672) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 8560181044298291658772) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p38463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee29f2c07901ce09f401f808ca7c704340a98146a7c3020c0f193d6a7bf076406f47e78fce098a9eecc91069631123cdc66525d103063cd80c080d7011402d806aa7b7011497053d9821211bc06f53d7821211c406f53d5a69602429e9cb3906922d2a03ac04900e94f4615982dea79f01f43b753cd904e1e029e5c8af1042207c1b453c98f7620a29e3c41109451e5e060883d0f2d4f161b88400a7871c441aa53c182124ef29dfc829107b231c41e53bd810a0ab406f53a18c4e4e829ddc0fb2773017c15780dea76f0f9424953b5a6b608029d8c1cd00f64ec29d9c303130920ae46d875e8f3303043cc88b51056189c1e153b182220c0c3b753af81960b7a9d6c03501214eae42684948f3f1e7c06053a989be14da0a4c05302b205229d3c0c7274b036416d53938b624e4a9d1c78510a14e869a483c08f2b1e54060539f827a13a2459c8cd11661c029cec5b109314e6e06380d905bd4e661a589a68f7b1eac3de5335802a030499a876c8fd721e43f5539781ba129a9b0c11326c120c64098830a6974d2c06053958f2e030299bc31701824cdc0b752ad81824ab4249539381821264956d2ad0f294e4607d82d6a71f1e143c7425f862e097a9c6c1e105620d5a9c5c07d04bd4dc63889370a7130cec16583688eef1ddc3f05387866a0d141b0538591b6201e4668806a70722743f4536d80b64db29c0c85310261e4a9bfc2af05bd4df645d88188eeb1dd4429537b855e08da9bcc72f26ef1d4c45c88cd11951f8e45587e2a6eb031c06993408e631c4425685210aca1cc23bdc77b10b54dce25485b8a6e31c64397536f91b6219e4668866a6370b4c1b04805a6ce201446c931a917722f445d479d8f3a030242ac8cd10a94db60809340a6d714bc272531186c24c44402536983c20d6a9b3c2e506960c6a994c0f926511e8e3d188c70f054d9623980dea6c711fc2d1536180ba07940a8535f84c21f9e06093350fcd4d762e3850e8fb722d43ed535b8faa1e1645a8784a6b301540a4406b81ee01aa3b7c0550edd4d5e46c8804a6ab041c2ed820ea6a7011c95d478d918e1e329a8c8d70ec54a5e388931711af1d4c94b88d6a69f231c3f3534d83860644060808f26971e54462878aa69320c43bac0c10eea1e7a9a3c79901814d1645a882aa6870dc41e15341808e01aa99fc08708da037a99ed33d01814cee99d80c08f5722d43d5533d8f5622d43cc533b8f364b440a3476f81821e643b787ab029d4ca604081b126511e9e46287a6a66301549985339913a1efa3ddc8c70f75209e4628826a66f1eec99ac8c70f2d4cce3e881fc830f020c0c3533182224cbe06087990ede1eac0a447dd822605423d6c7ad113a1f72996c7a7118a1e02995c7d3125f231c3d147df832224ba3b9c7730fbd062e041811b03154ca602580a2a64f031c064835a80e3016c03848a98dd21de63bc88a8a64b1c643b092810e594c8e024806ca507020c0c543558e324a0a1a9c35501b20d4a401c58509c51df63be8802a64314c43a4531f8442088c3874731899e216c398877b8ef6230298ec56f03e216e298dc81506c54c6638d86690e59067e0b6819e8eff22dc3bf88d7262f1c643b152f3a5e6201298ac8830ef64c4e40e8362a6231dfc40a530f902a4c363bf88d7260d4c2e1698c1aa61312cc2989302a60f1c843b153058966161c981c13d09c94c0640a87fb91b21fea97fc5b710aa233443f47778eee206297ec7110e614bee2bd875a90af22f442b486590ca23643e252f982421c3a3dac77b0f694bde436888510194bd646c8864a5e7236445b52f18b12026410281baa5df161435f83a308954bb629a87670e894bae35d857b0812112a974c75f0dce235c46c88a2895322ec45e8880893f127c06584a8a5cf1c841a4830aa5cb006c01783aca5c7141427e8124a5c3016c080806aa5530dfc95452df8c661c3a96ed2dd1da20f5c76152dda5ae3b541ed8ec0a5b71d9c34652d98196036c10452d787d60f5476352d580c21ca41e552d3905a4b4644e87aca59f018423a92cd879618f6319863d0e1d4b2e17582f6a593034406b8032a58f1c4c30692c58ea6222c45e88ce8a171ca4285806108ea0f2a961c7270e894b063a18536a57f160422852bd8e061c2428652bb81fe4ac2438c8c510e14ae6089814084230314069820c84170844063820aa56f1b0c3ad52b58b9e4ace23884a6a563016c03752af820a0b7a956c8c510994aae15986d8a553021c23a840e8a231444382850a8baf177c2eb875aa54f17342e1875aa54b1434285872925494a86043837925414a9623792a380c20ddc1e5406d80b6040c03652a1885a11b4207529f8e1a0bda94ec75306c2232c4668816a53716243ad52998a821d4c432929791b2232294ac21f04e54a4e45c8889919a2222948c27f251f1d4c3fa88ab11a14a36361928b8b021d6a944c5630a854a1e08c812303714a1638887190ca6195c32c86c525071cbc3b09281916e49fe46c88d6a4fb048c0c2527b8e221a042918732a4f31c4438e8730a4ef49dc19a833d16b549de5b58339192149d6679833b181949ce19e833f17c949c65b5833b166d49be25b84b9006549b635782cf0dd949ae172834324d30cd418c423f843e0ad411f52678d5a15b42105265859e1abc13f425584620952396c7110e59498e244848f1ac5) (ReplayFast.packedGroup 6 0xbc42068032a9b71464a6cc71925f9535e15b8356a9ab21fc44088551176133c37b92fca9a70b4c37654d183f216faa67c48b299b1ab421354cb81421d54a64c26b0525531e2fc85f70065526e2b7949aa98b146426784cd024e0e2ca61c1bf08aa07ac24085bea92b1594a4a4205a6fa0d8a101c2050406037aa60c13d05f552dea5b872ea97f0b3c14054bda762286aa5dc6b90eb552e6354875aa96f19ec50054b380f601fc2b085770afe52caa5ac07b00fe161c2be94b3947e525451754b1a6ae1f12a57c26b0d4152b62048a3ea95715ec50d94a9a93a29aaa53c86d0a8d5296135832aa94709aca50c2eb0655527603f80792939527e35d8a1a850708ac141549d8916109aa4dc07b00f20cf40fa81a0a93322ec97e549785ca0d2c1905495895a151aa49c2b7064e4da2856c08101f2037a829c57b0ab9404e02680a4a02340440e59052a023404c80881d32159404e0e881cd03aa404aa23c107288d414e0e781cd20a552463c68828a91f015446492d3029d52362fd869ea917160c0df5489a79a01a2a43d48523c60f9c8eb548587a60f748ed54839efa189c7ba54818aee16040c2801b014951fe02280a48b3f167c25d8556a8fb077c08d8182a8f71b0c22945e98aa249f22f1c5e90eae178aa19c08d286607f2a3cc12105d6060aa3bc10100e951d60ef8150a8e707441818146a8e312ec2bb85950aad51be08a81d7034a060aa36c0e90082106c048542b8d7250aa0c3c183030e048c2ab53ff83b6083a323c60327fd190e32186470e1d0e061c183810e1d51ae99481b1051651aa3f3c07d05461f9c3cf801310620ef299bc07d05464cda3f3c07d05460c5c3f3546b8bae082aa34c2b128c5519e9a083aca8cb12cc271540985165022a31c10905bd518622e8794a8bf03ec16f545d806a0f9420d806928b74e3c047545983ce0542a2bc6bb0d4951569808360a8a7006c95853338f4e4ccaa28c0192561513e15982daa7bf01749ef544d81b2081aa25c2b1255d512606e84a0a88f173c10654458b0a1d6aa21c2b105bd510615881e927ad50fe0a0811705ed50f636c943b8bf61a92a1cc5b5092550de1b683bca86b07f404794338f1a1f4aa18d341076150be2b88752a85b11fca08542b8bea1a92a14c5fb0ca5509e497812ea84b106c04754238b0a1392a10c5b503f9507e3d39358a83b11bc250541ba6ae22c2a0cc61f0d15505e01883aea82b4d643d387a0a8271e5499953ab8f2a4eaaa08c2bf0db1503e1758330a81b0c541a8540b86da0efa9fdc0a527f60832a04c445014d4fe635e828ea7c7207c3a953d983b6081a9eac6ab10854f1615f8356a76f213424953b18d761d6a9d6c6bf25354e7607e8441014d4d361bb83b0a6871d4c40f8362a6830df41bd870ea5bb0afc1ac52d7808e4ac2967c111029d4b363a1868aa4e706c49fc5271839e4cc2933c07927a94996072934c91b30184966450b8a16143246ac37f259d097e03e825e91a703bc9db48d188ba4e72467c07f2789233615393b09193118c9a148c78cb24b72462c1c527c501be030806e917b01849ec4149838a052245ac079275922ae1f692d680d3014c034460b8e26182a0b7c07b02dd024603c8090812701e4049426180fa09820b8c07b02e105ce03d8172877f01641df408d80f202321ffc07f07fd0ef602c83bc878701641e143c180b20f02119c0570465053e02a814e829701540a5414d80aa05320a3c055028d0ff603f83fc811f01e404748a18916499a268c71509a1135638a84d489a71c5426944cf8e2a133a131c07d04c5100603f84008e5f1c4439747338e221cca266c7150999227e9399270912b0cec932460d8e261832303c7130c0d18263898608912701749a0488b917a224a41ac8bd10691ffe45e87fe8fc322f43f047b3917a1eca442c8bd1115210e46688c89077233442147f1919a1fc23e3c8cd0f8d1e9645a87a48f2b23143ca476b918a1daa410c8c51075207e410881e901f208440747f990421fe23f2c8210fc91f3e41087ce8f6f20843db4883910a220a436c88510d9216e442885a909322144244839910a20e23e6c8850f9922364558894908f22ac4234837915620da409c8ab11191c0646c87008d6f204c35b489d9026228243dc81310f5218e409886290a7204c429487990f2227a43bc89d10ed218644e88608faf22743eb476d918e1db2412c8c710491d4e46a87529197234c3a948c991961d4a458c8c90ea5226e46887528ee3233c3a9470191621c0235bc89b0d6d00563b880148edb1db400a476b8ed600521a7c317039a0a8c1a7537b80be4dea984c58726114c863939320a56b041c95a440f810e103a055c0810155029e04080a6846f017c11b423b80be08ea11cc05f047108f602f823c84e702141395295810a4a521e5c0610795054602e815080e7016c03940a581020292051c081014502a604080a8a4fb020c93e4185810606120c1c083030506260418188a80f012495d423f80be08faa02c6bf0eb5500e0b281fca80307643eec05d0fb94ffe3008032a7fb110425147f591561fd29fdc4450bad4fe607c8206a7ef01740ec8150a7eb1b0c22553f38bb6082a9f8c5d527df17743ad53ed8b464fae25d855ca7071af414847bfa7061efa9f4c1070945204643c8810a7cf30ac1a28c3c907f204c41f47b9918a)) (q (ReplayFast.packedGroup 6 0x28bc211819b14e21d9c9f4875aaa2f1c2c30d54b390b6232a9f4ca011f0628bc211807f00f652cca4a8a3f033629c43b386bb0b2a51c42f085e508da4fa2a73d5111135530e2b88a1b0d7652f60cd8a71296b1d9c3ad54b3833629c43b38f83145e108c38a94b30ae252f2a59c86d033629c43b3875b0d521af446594abaa2225eaa54c3952976296a94bc51f1241108e2b08423149e52cc2c085770b0621a450d8a3f12a2215c1c884ad25d6134a211c56100f601fc03c8517252e5254a5a8a3f12a215ec50d84870722108c422885709aa4bae0958920a52f158403f807910d6211c94b8a3f0af6286c243839108454a5e433887f0a2e15842c694eb0b6d3e0e03d807f00f2228451f899b0ac216142bf8a1b149e121ca72886b108e541c21348a18af212d42724599881251c20cdc19b11724a5a212c17d281d066e433883b2952296c03d807f14d61aac0cd85612966293ca5594e6833752a452d8a6b0cde1aac41d88890b321c64395807f00f21094527819b145e12cc27484e50716145445086070e5a286c2f688bf0d761de45008685091e1b9c362869f087210b47c1419ba952296c33786ab10ce20ec2cc87190e2201ec03f856b0a325254421949d0e5a28fca888a1b118210244bd86bb110653141c592eb298612044a885b70b7e162c0cd94f70aad531642a88890c0e1bec2664425a952296c53586ab1076166403f8079298a286c2128a2f2a2b15c41cc8428884b20ec03f8079096613a41c584252997122450054c58b325314517936b89664daaa62c86700f601fca4a8a3f081201fc433807b292a51c451f54a98b324a5c45c88b70fe2201c433927f2952293ca5986b9298a286ca659515147e12eca6a551580f601fca4a8547145e12aca8554cb8d7252cca65875aa9e312d427454cb8ea201ec03e89e114d653c44bd94cb137e54361a2831ca997532c1358951285615a4a5654f18e9a1d4403c807d297d531694b88b90d72219ca548a4f2966201c2cc94c50ea2159c2ba8571147e254451784b529e213944df817d0eb617740dc54c5a52e22ec2cc87112a0e1dc44f083352a2952a694b88b910ce20ec2cc94e3145e531450d95070ad652a2a62d50d071601fc94b88b910ce01ec2cc883b29c628bca4a8a3f0ad61ae428c88c1110615eca62951112f6530c4a883392a2b26fca89c2eb05f5530e05094c2aa230cec4f054c5a52e22e443385991076538c517856b0e22210ca62897b2a1f1abc53554c580fe4a5c45c886700f6166441d94e3145e525451f857b0ad61ae4460888310aa201c3e3807d2a222544050950f298a26fc37f831eaa2315ac03d807929ea0682a86c07f252e22e4433807b0b3220eca718a2f292a28fc2b586b90a3222dc93f8855099a12aca8694d51435543e2bd80a102fa06f2a6ac57b0e3217d4204855729aa1a7aa86d297117220ec03f88a114d5538e03d807f00f25434a7194e5147e15e4274838b0746280450d8487084554362b085630ada28fc50d84b52a170e8c27455098966139aa83c6ad14d5537633e9370a9ab1b142c5875ea96f0d24186499b896613922ccc59929aa28bc2b88a1b29ba266c2558709296e296c35f950711725362a83c12710aa13441c5861aa96f266c25594dd29aa28bc09395071172215426883951401266e2cc94d5145e15cc4a894b7147e15843a89507117222dc403927f29e226fc0be899b0ab2162c98b5507a9b25376a6a94dd145d5356a5b8a3f096a16642b08719027a25442ba8a1b29aa1cbc97e851509c60e8c500867514b553564a894d51171536e1d1861aa9ab16643a88079024e01ec3e3819d13c207bc49054b78b3215a42b294da8b33049c03d80790b321d3ca5b81a329a952de3e488bb252f1c64a5b8a6a8b33166494b950592a20cf44f054dd8a4224822ccc599147e049c388807b00fe01e445888cb25ea1f34a4a81a329b553564a892978b3228fc093813d145e248429094e08b3312ec2cc94d5149e15dc0938719252e54144df89e1067a25440be813d0272156451789210b161484a6e5505866a2782a81c2eb2a0309ac19852978e22232c3e685770e2201ec03c88b103464d5c4a894f1137e266c0be92970b161562a6dc95125e304f45174599897653545278577024e16642ab8a6b0d5a4bc22ccc7190b16166446d87632a02536c4df55018b161c642cc88db0ec60d043af86c505d60cb42a9832b2a0209ac4bd55018d521acc52d94fd8bea1a7a978c4091435266e4cd834913c116662cb85990e9e15dc03d80790f8e201c0d1895129e226fc0be92f0a9e301ec03e831d29b70d144f052f191da01dc175832d06620adc06f820325e206ec50d80970d6a25eaa6ad4f1145e146409394d5024e53b4a788a2f0a3253dca708a3f00fe01e42db858b29b622e43e388071076215426786ff29fa1d3c2138a1b29ff15ec2048556a9fb01ec03c807d03460c7c4a889bf29f715f4a7954dba9e2536c51754f98f9a232aa7bd4e1097628faa78d4f1027a2544a7ac1f1124153ce0be8558a9e353b438c89210a4e16fc25492fca9df04f44a854ed940253ae2478a6aa9d317e401954e7947e53962c68544a9c701ec03f84ab096a151c51f54e180f601fca4a84ad10d2537e42b84cea9bb4bf4093871911da01dc45c88b710aa49fc267876309560d042ae832d022e) (q (ReplayFast.packedGroup 6 0x1e8c097529782424a0a7cdc055265d1ef60868195039605bc3de9358842b0a6410a827704c13e0e23a8f8294e33e647cd84f31f2929ae0e2933d02990b8629783ac85170a2c07d80a685b30b8406482d894b706c417d4a4f8b1202840df4a3fa4fe1d7a517c2312309286e5a8833d190d28062f7860893c316e44dfc88311c125ee42b88dc92a3057c75649218ece15fc3ad44238afe138a1dac4bb0ab10d9608a8182833725ec21183b5137e1f3403c836512a201ec0d081a3033653d4527419b86ca25440cd8a710a6a4bac5174423937e4a5c5178715084625ec4654423a52e28bc1da819b14e2108c3a789bf06ca254403d807912424bac0d1492186ca2544a7a87cf110e1f2442b87b30a2a26fc1b289510b7e2484500812b09aa0f940b449bf86ca25440cd8a710ae615bc5178a4f0a6a0ed24bdc3652a0921162c194b486cb0ed41b28a3f108a293c2c685150ac601fc03d94e510ce21fca7685b6908b066c2998a70884714cc5274365833629c403d80790afa0d9453584230eb61d9c52789e112f6296c38986ab076a1cf450d89bf02fa4a5c517856b108a3c943388a00a52f066c53885310769286e0cd8a7100f601f419a8345063a203c3a9856b0a6228ba4bdc57d08461d6c4f08a6b06ca01e403e9297143625ec35782cf05021fcc42b85f5076a066c5388767149e049c28a873d0c2a0e2c26f9465145d286e94b819b14e215f4211875b0ece293c1b28127293e26fc0be92f10ada15ac50d8a2f014212d41d181bb0ab24ad422a549f833629c44f08767149e01ec03e8345063a202442b85f5076a145439e85310c2a28bc1c594658ad61352978c17d033629c42be84230eb61d9c527836500f601e403e884504d63c4294bc19b14e215f4211875b13c21d9c527836500f601e403e8751066a21144df817d05d606ec788832d2127076c7bfc2b706b1108e94b86bd084536ee25a84e2884725eca8887130d520d9435d8a1b1b761fe421187529b7725ec3548a6b00f201f414082cf13c1108e2b892f086cb066c53883650846293c2b58a2f084f14c4450442386ca15f40cd8a710ece3dcc3ad8a2f0ae2527a1b2ca6b0afa01ec03e84270eb6108c4f081bd037e05f40f589bf066a0d1418e8807102e0b4c1b244279b76109a7b9c5351141109e354807f00f21aec50d94cb084d36ee35488470d72296c35e871329ce25ea211c57d033629c403d807d0ece293c4f08dbb12f6028450d86ad293a21049ab842302fa26fc6dec3352a1936ee0cd8a7113c21d9c527807900fa1abca8882cf05021fbc3fb87f925ea21243a987130e2a296ca718a2e908b15f40d5842380f601fc03e842308121aec2ae855b21261c2434f82b908fe1b62211ca6b0b4a01ec03f807914361ab424584271092108c4658dbd1b7611b407e84a4884752ac4f083352a0626fa1dac19b14e228047b98127076a108c3aa8767149e2114517856b0a2e3dfc43f885509aa0e5452d93e98bea186a7bfc19b14e2108c3b38a4f108a28bc2b58f73024e280428b94e1147e29ac24794f713c21d5c03c85bf0b6e07d42c589510ab2155c0d587271efe14242368f8386fe0f2a422c4230eae0ed4a3244239ee6049c500807b00fe01e44228a4f1f0615842118a2f0b0a161c2bc8a1b12a228fc24394e510d621bc42387cf084e1d3c0d14f83876a066c5388f8312f64fa451784e30e0a1d143ad86c10d114fa64228a4f1f0625ec1da8a010a2e1d6c36186c11436127c52d8a6b0726122491c4f83876a3e0ca328a2e9f0754444228a4f1ee6049c500950f29523e0a94bc6b914b5212e3938748908b21144bd951110954946360875a908b28044228f358d7a1d6a425ca01108a0ed47b981271096296ca328a2f0d661c4ca61839529664a5c26a484b940252ec422c57f084628ba1dacf73033629c41da884512f61b0c4258a2f09c252d452783b5109628bc1d18a5b108a25ec7b98a0100f601e44f08a6b0ce2123c92893e90ade2544050892103f2149479a8f7f1e42075c083820ea7d31aac38986c31196210c3e688a529361bb44a882c301420a52928c33d29dd212e1da884512f61b0c7b981271402212c527856b0a2e5384a5694ea9097108ca5e48459ee60ed44228a2f2a1e54444255235886e1d6a425c38b14024a5c5008f73024e108c7c18a4f0e2a530c4254f838e2a15ac28b884ba9661352422c19b14e213841d1923514b61c4c359813d12a24ec43b38a4f13c215bca7c949a876b3dcc50d83b5108a15d4a7748459ee6286c1da950709c20e2c03f80790852212c3e7884512f61af47c14845824e01ec03c8845246b0cfca774f838eb6066c5388767149e2784a4d94ee908b068ca7743b594363dcc027838b024e280403f8079145e0eb42b88379076a541c21443b580f601fc422884110ae4bd426a94950a2e28fca388a4e87570eac00f83b49ee73dcc5008f83145e4fa4527851700f248d4a8e8a6b091e3dfc216849ea46b3dcc5008f83145e4fa4527851700fe53ac50d8487093e49427b9ca011f0628bc2118f73072a296c35c819b14e21d6c30e873f05f93dce5008f83145e4fa4527851700fe01e491a8f7314d6123c91c95258866127aa91c89b2a431de437654eb80fe01e47bc844129d64942a8fc0fd014d547602684392a370de41d655198bea185a9f4ca011f06) (ReplayFast.packedGroup 6 0x411c06980c500be017402d820f120a405470a815b1c79405602f805d02ba059480a4905818a035416f80d3041e017c4828917124616d416990caa2f30b4c1b4513180c2017c02d8e73226209348bc55f38e4e493aaf8c06100be016c1ea83ed1ce544ce02f805b1cea44cc126917aabdf09041218e90abb337dc0ab8e12a4c3385c0ab8dfaa1ab017c02e805b1cee40f40ac90d49f1b017c02e805b24c238540b18f8ca4c3017c02d815d02ae37e2814c05f00ba016c729815d2051493e030805d0966143a8f5d46323d54796a3191e4a08f411c188924d81ae034c030805d0b461c9c25d850ea0e33a840ad8e18a08f57648239070a41b054c70c510fa21e05640af8f90a21f3ed40aa9018a1af08cc3d6814e929f4a6c4a750619c42054c703504781ae034c2d1853109ea46f482387430e82571c830906d8af64ec2830c06100be009400b83ad21ae418488e910f2212434c836862513e227fcae489eca0c3018402e815920c2578286bc06100b6392c76a8ec11d6a0f44af05071a0e24832823c0d7018a129c8235071abb2016c06b80c50e8646f483884a71da541c6838815921ad41c6030805d20e2419481283df2bc146f606980c5041d188e31191bb235a18848de4623a4c24934311924ea4c318943139260a41b571c90655ed86922722af5c06100be1c94a1455d991f6245c28a890506924c1c47085311106576448755e986924c1caf3c3612bcb207c47155e38afa05f40dc4987932a07e44c355e193f224240fc89c8abbf0c0c8814f9782b2057c7cb506da2120fa488e5061a0c20f7c83655ddab92246aaedc0d5018a0b7a86bc05f00b6435c727824b224d57662b585b6abaf15f43ad55d5a266092c73155d39cb2090474255d19cda45d4126912cab9f091c121913eab9b1b04a8b82f6a08f017402d90471d3e056487955cb84863b52ae4c06100be17cc32951c980c2016c74e82472391571e06b80c5094d57163c3882d07b20ef40038068ab870db41e783bcab83012403855bfa5920f2aadec47d079556ee06d80cb041d56e621c95b786f2103a2a8c551250556d698f8236ab67028c94d80a6ab6314fc0b952cf83964b3aad7c05503a61e72ad6c0f9034e028a1c3c4bd070e1c3aad5c0c501860de40278032ab53154c95455a7854208caad2c1d1029d568e0fc95a1840a1ccaacfc4cf10ae2062acec6970e1d566e02f82390052037aaccc8b91112181a432c865034156463589590ab2f011c03855958b06179aac9c4bb0aae3e0c2895591872619d4303558f83b64bc2ac6c6ab0ad6145c338958b872a5312ac4c8a50dd9561e2048452ab0b226c423842aab070bbc09b82faab03158c2c68540aaff1b0c0508290aafb1acc19d822b05960a12a1dc087010a50eaabdc12705f955e616186e8aaef39b48c383d3231155d644288a6aae73edc533555faabe185aab8c22b0c1955be24486e6a0b7021c041857d0ab53c2682d8f0908263c1282dc415082e416aab6c371266955ae0679569805208daab3c70d05f15596299884aaaa71604aa95563a4fe1d82aa9c087010a50ac040802b00321aecaa95561824e134aaafc70b05ed557642d84ccaab7162422855598d8a1d82aabc8432aab22e43994fa39f6a3e8c0c88eeeaaa70ec422955518ea6203c9b34979810e0214358942b12f13ede04080850d820a4a7c4cf2b1f6e0c5c7c4554f8102020c2c3813d037955362be952ea6d715fc9b55451810e0214a155377818651421aac71106960d527c4c08101063e247db4f55a9321dc279ccf3904f609dc7aa4f399e7209e48a04fa18e224dda795c0851f423cac0c881951f613cae7d08081010a3bac0c78f2aa6ef4ddcaa5c67d0e5d552628d9547895a133aaa2c087010615e4a9f55438dee133aaa0c02700320502a9fc4b50ab940363ac81ba9f1341cc1818f89201a066478146318c621c3a839c081010641cc7cf81991e1d54f644d87790dcd22a6454889aaa77226c40986069f43020404280831e2241d40cc8fa0aa73033c06182deaa6f0c34a9a872e91af235c3b055298e160bea7dbc08101063e967db8fa4a0f31c74a9b4fb7aa523edc0ca8f309f4b3e9483c5537861a4bf4a9ac77d118554ce0b6941b063554c625384508a8716342a1552f810e020c9f5538f806a01a49c788b4aa5b009c0668150aa571de444d54dfa9be1dc2a59d4b309993e967d281991e2d54a60c781911de1549e02680a6aa230894113870e8ed70dec25983ac8427015c109876aaa1f041416b550d8c4e0f02a83c57b0769541603f84630f2905360ae814ca9ef07841938182a9eb1c7c3b054f3820a53be0ed80dea46b160491a54ed820a077406f54eb88de128aa73c6ab14014a4e337860d25261cba1c1c4bd0a060e0c387431180ba0c42981c4bb29e5285e2c1852f09664c0a4f6d4e713da0e5450b54e787320e444fd54e3882a104c77954e186760b3c94e54cb8dd2530e3bc88bea1270d4c175909306a6076c1038331034a0beaa44d489077952f677d815d1dc152ee35386bb081d218e29688630f1152b635d84a2a957091c774431180c21442184c3090df20c42a54c035082a023aa4fc53f07f91fb644e87eca8cb192411c416f839604440b7533d85620d62997c88311954bc604282b701bd4bae35d86a08f470f9c26487a300d10c9619283528f47)))) (q (q (ReplayFast.packedGroup 6 0x2954030805b144e14749d48e051c0129c610d81452b8e29c26d6c655028a36b2538c06100be016c8d48ec1275229c2702cec314e3090c5384e0180c2017c8d595f1235129c68af83ed22b90b8e17183ed07de492a171d24307e2491a10dc2e30436018402d8e03060f19546f842e38436018402d8e0305c63fe41f783ed07ca016c0308e0300ba3e547fe8ffb0b963ee40ac8fff1fc61d0c493936b121e165448993710aca22e442a84d485c7016c030821b1c063ff4ae385c71ff60f9c7f8805b00c2380c02e8f950b8e3fec0ae85cf1f72009400b936b0b2a0eb453884411f4e06dc1718ef48437035c062821b07b20f7c1ee83072012401480585c7094d0c1e10d8655060e37c60338916932b0c0c4ca430784360f4c1ee83d9060d29c606b80d3018a008c0c293fd29150f6e06b80c509450c1e02f83071fb2090c7e54307a6d6017c2ca8a7100ba009400b85cd0b8e173c7fb8f991f7a44441d681590882261c77d81b71f5a0b8e0c888f08437016c70582e3028a1c9c29987671c121d141ea83cf0436381c1838e0085c7016c705865500b60b8c1ea83db079e381c7068e0104360c1c6d6c9170a522952183c05b00a2009400b859526d657742e692a122220eb46fa8e051bee1044220898700fe11846ea92651be50b8e02d8e0909da13d4171936b0b82171c2e48e2685c7016c52a95c71c0e57fc22d83d71b5a0c1ca0c88eb05c62932183c0d3018a016c07983069b5b017402d8df101a603140e28307841e37d2171c05b0436017c6fc805d1be236b40288301060e383c17186308437016c02f8df901aa031414d82df1bf5086610d82190e010c1e9a39345078600441ba83730ede0c1caf043018c4e0aa49a39345078600441ba83730ede0c1c18095e18e5a1c0445b55dd8b96173c70483d51c0d389e70395f72bfe44443ad465580b6169424886551c4e571c70355d3905a4d14968934700124d62713c5a50caa124406b80c500c2016c71384a71d81542e1e88eb49c4f124432a8e272743035c062805b094e398a98cc92725fa4c643998717123e196433a95dc9c4f195406b80c5094e389a998c5f30c2d499601f9264a49f1c24381850ea393008c00b9015a5360502713c491028a035c06a805f00b639d47138ed10a46405453790f98c4e1b6476b4e2780b612440a293a91d6a0f4476a8e271d1e418c833c68d0d1617cc30d506381aa031434686c105b5389e02d805f048239d232ac4911c4e1954831906707a643e28b2c07b24c943e60a293a901ae031402f84a70486468a833c0d7018a018402f84a7048646a2831c49120c60f4c06b80c500c2129c8ae50639c4e19540a293a90922035c06284a722b5195632a83dd0922411e06b80c500be129c477d1b10486459232ac14511de124406b80c500c2195280ac5230a2e28d47eac729249d195625392428ca3195438186509f9316144cd4e278922571c02f8a719faa090c7e445b9a40e0f4c90044918b720f941f68491028a018402e901514e246f483193a920ae05648834a71a02a16e41f6849101a6031402e8a71041e389a80fc6130eb529c60af815914e1389e030805d203e05547dc4a7589661614a854a318e321d7a4aac4090d3d16e60a285b911df148c29289268f33154c2d145b980c2124402d80d3018a16e41078e468b730514030849100b63b0c29b805d1c3e123cafa815303e2380c09e8954895f1b0c05084548923120c248848f028a0f541eb83d9079a29d439988b9116e230442a927f1106389c518856b09aa13342dc86f7095e1e640a989228f3323bc02f805d00b6014470a87630ebe071c15387989c4f389c24783d707aa121c50e95f50966051453a87331182220c98e89550b0a4e7c1d1868c9c4f05141eb83d5079a0f6406980c500b63b6c88a8ebb27523834afa8153041e57ea6ecc37107f929ae0e59330930f034c011929b030924162bc875a91cf014418182a711ce29aa474c05f00b639e473382411d2521f643e8dd9032a389a43ec199031e375a0a2d047120a21f43a1814501aa0314030805f11d2462416f91c891d30354062805f00b60f6473682df2ba5051648480d3018a083c482887d0e86411c030805f00ba016c02888e92bc2262c87790cd1c82406422d830301de051487592dd21f20aa49d0487d920a145482395f90a62261c83389f92bc227c4afe887d24fe57b4983506781a60314107906701aa031402f805b2c0239ec734824105be3a52b00c06100be016c1eb8e5f048a39caaffc06100b657fa4c3c0d3018a083c4c5898720ce57eaaffce0d07ae380aafec56b0b714456030805d00b638941eb8e1ea0cf018402e83ef07b2419c0ac9114abf7018402d8e5107ae391aab8c6b32ae157e682395f5121157de03095f707b20f947f855f780c2016c70183cd1c0149362b19350a24352440475111804a005c30983b0920b493406980c5041e444448295e1224144464829047249a018402d8ed907b24922831c06100ba0f648318159222157d648b9015891e248a482c905202a091c82383ed2bea57dc0ae8908abef034c062820f01aa017416f9016abeb16d40b28916a02b411c06980c500c2017402d820f202a387c70883d52bc1405682380d3018a016c1079015122e16d49268e4ea02b034c062820f120a035402d815b1c76090416f8e3e920b) (ReplayFast.packedGroup 6 0x4436030922b00ba415c8de8a710b62056448b4fc181ae031425380610c1e134402f91a104963f0281cc67b12453f2e2f986149f83183c268806100ba415c70085db220e056424091fd0a2a48c41f98743106e249c45f873289a3019c1ef83d907a6086c3078e0101ae03140308fcb09a216e425384670961134610d8e010c1e0f4c1ec83df1f96119c06b80c50962129c7fa860f07a60f641ef80d7018a086c70084671f9612c4253923d0b163f0496644b183a614542d285330a5e249c48787331172215426884b1095a40be9ac859310f61ec27e0d15b0a2a018402f805d0e52144c32984d70e863f043bd89269f97017c02e9039048640ba7e0c515121e0bd48ad872909a212ac38748e780a203ac0ac88e5124e239c7e54e1180ba016c0e481d31c21183e7008fc109be443400b80250762183c10d858b22b6185c8b3c743062545863bc881f0dd21d3c1b0515d907a0ffa7e0c05b1f8245728afcee91f9b091c7764fc1abb63f3402f8247049a3f027e6c05f1f9a090c7e2515da2ba37da3bac775092d457602d805f1bf20904aed8dfa8ef71dec399515b80c2017438487030a254566363834929e9444e3ad87410a6d44462ed95c6a21b086c2c5806100ba0bdc884c70d0e0e144a832c1f50b7d411e12391e09fef091ca424fe381aa034c1ac4fcb86024c92713ce9104923b6a700c4ed043519561ec920a8c530fb4903430787ba0c1a276c58b06210c1e1ec83df24b1086e06a821b060e13b47e58ff70caa0f641e983dd1c0218a471392af0bd5389e1ec83d307ba38047fb8e0b81ae03540629109094538067f1923f0b8648e2314cfcb0caa0c1c2768ff70c520f741ec805f2362091c8f3465584360c1c2768fcb1fee01847138e010caa0fb4705465580c20b8c92183e50caa48b2713cfcb09da0184713805f2356090c8af4a5181ae03145284e279f960f9c183821b09da389c2e18ff701ae035406280610946411c832948722134adc16d506580c2017c12391a0a08f031406b84a3060e086c2768fcb1c4e170c7fb843f0eb5402e161824722613e6612e926a9c4f3fdc06b80c500c249241f383ed245e49147cc8e269fef03540308ff71ffe402c2e691e4a0170184aed91e107da478a7ffc0d507b20f747fe85cd2bb6479a7fed1eb24ad3fde02f8ff707b20f7412391b70b9a46c27fbc06100be091c8d685cd1c013f2e276806100b63f2c7fb8e011cbe576c7dc4ff780b63fdc7fdce6500be016c73b95db04823a427fbc05b00be0f5473a8e632bb63fc61208e8e9f4f1dfc9b846559fc619543ad86131f4d195601280170ca93f8e012801709c23f662c083ac9f97035c06284a3060e13b418885cd0b864ec27dcc2411d153eb695383109f4f3f54af986849f33009400b843d09c20eb2713c75b14a310fc25144ed860e13b42e988e98bb218a606b80c52762128a276c62909da576c47444ed84360c1c3148e271f3217042e484ed079a016c01280171f4e294474d4fa780b61d6c3078ebb0e8628a635c868c8c1f137c6f844ed9c4e18a402d821b060e3a7c7cc84ed1da913d676584171bd513b63a185c90b821d6c17a84f509da183a505c9ed14160e4c5144f9980b6009400b83d707a23ad476984df075a37c42e491c89c4f18a4183821b00c2016c01280171d823b142e48e2707c629447584e2780b618a40308ec509da18a402d80611d8e0c1c7628e2704353e562b295469c4f016c0308e9d0e8617242e084f50eb60bd4307c70f0c1e1a32314c3070c5214bc1e983e501ae0314030805d1c4e171c2ed85d30bb241948898159121e1d6c1ca84a30d7e246a713c06100be46a4705c24322b918a618386290b8e17242e0852f00c2017c3ad8df11c0a0f648d0824322b1381602f91a30486456a6f8c025002e0ec435f83ac9b5b43cc1ec90ee94e3441c1ec910894a3137c32ac3b10caa0eb251fd23b0bb6443232ac6bf239118a6030805f0c5246b412191608c530f641ef86290ba6176429786549423485ca3491dc8cab035c06286552482480c3a1875b132b128c35f868c8cab009400b83b1280a0eb2314c05f2366090c8b343078caa37c432a8307142229340a28a550cd218a410d80d7018a016c51f93a9132928fe50881450d152846314814504364ea432a821b060e18a451f8df1028a016c53895c71d6a29442448a111c161a32538c629028a086c03087290caa0c1c51f86591be2145452a80d7018a017c02d83cd094e294473a8733117e1de434685f30cae1b149d082410dd528fe6f8814514aa035c062805b275238144cacebb079a129c76a4629860e19544ca8a7107b20f7c1ee8a3f00be18a4ae391b094e3265432a814514aa016c5388fd5149a19a46d68eda94e32654183865500be016c32c8dad1cee18a451fcfd5149918a60a28a550c52189c3968a3f116d26561838655028a295406b80c500b6289c28e8a71132a3adc1e684a71da1265602f8655028a2954513851d00b629c473b805d1c4601841c595c7118e1ccc45c88b710aa49fc26886f7132a1d8a538c655028a2954513851d060e0f648234307860e29c432a814514aa3814707806100b61a347634e0f80c2016c52a8e051d8e035c06284a714a23b042448a111c171afc8334e058cf62942538c6550436018402d8a710902382c26f8e011b5a3812705c481028a)) (q (ReplayFast.packedGroup 6 0x1f543d8887b01a60314011801701e607f40c68199031e379c71980a501460614a4086c30a721d6c2e48ec508ba164a241c05b00c2017470f81f70886391c0e2810d02a64d643d587d52b8e3b04079849103fa06340cc84831bcd12462d884908907016c03080c5002e028c13a848311d63a02241c0f300b6018402e8e1f038a04340a993590f561f543d4934f00be39cc069802300fa0a8410b8f9b2716120c18a81fd0306063c71948eb818a005c051805f00c2016c73982871f72397a2dcc1990b711e9603e82170ed916e6072808e888746f4030805b04223b0c2ed805d1c3e172c76281d31d8211742ee84430b06017c73980d5018a14bc2dc8e33255e3a2c07a88cd21263aa22dcc05b00c23b040c6805f1ce6035402881a71bce1d6c03c803d01d237c47589425255e1e2c745829b0f29110e06980c5040d084602d806101a6031401280170a2a110c262851709923ac41d685b90f4a08442c082088f4b016c030805d1c3e055c28a80d300461e9448b8e330a2216540c242119be208423d0c5d1062116e622184c5004a005c030805b09923ac41d68df100ba387c0ab810d0b1216e43d08127037d1e8628a875b09da034c062806100b63b142e8820e8b73009400b83ad00be018402d8e7300ba387ca8e844101423afc760807f08b2576c745829b01ea3e6c0e281cb1c8e56b4719444380b6018402e8e1f02ae145409380d3004623ac2dc8de7088638cc0c281af1336243a221c05b00c2017470f8157024e23ac2dc8de70a2a031400b87a1014a028c3d284430d860846030805d0a221d6c2e882108887018402d8443088e3b041f08eb08f4b016c030805d1c3e055c723818f11e11e8602d806100ba387c0ab8515024e243c2c3899a8b73016c030805d1c3e04343d08e33039650542dc47a1807a016c030805d1c3e043402f8e7301aa034c01181852506063409787a10f4a1e9c3c7947326b23aa405781c5064e02347238e8104ea09e4a878e8a91d71454030805d114214442c58595028a183e5138523146916e601e8195025d135e01280170afe3f62258c90b0912248a16ec199286907de06b80c505ba129c0fb43018a6e161410dc4b309d107de258860f00c2016c0fb8e9d1d360f3474f41f78c1e12c44748fd305ba380410d858b00c2017c02e805b00a21d0c2dc85371c22135c4e785130e5228740fb8ec91d6239cc760846b055203cc2d888eb149a383c3638a4907261dd20fbc60f09623f4c4748e010e86086c2c5806100ba0b7429b84d70a261ca450e85b9139e384432c851500be016c233910703ee0f342d88e711d7a189c52641f780be016c0288e751b5e3b5c3138a4d123e29bc47681f70601287606b80d50db1273e030805b1c8a392c1e68e4691d3018402d85e71d623b041f18ec68bcf415c75d83cd1da916e6258860f1fa6380406982dd018a082409e92c085bb12c43078e0104360354069806100ba016c02885a50b720b742f3910d11d23ac47238e1f1c06176c9f781d31d8249cc22e8de700f20104074841b255e3a2c14d877524ce1b8c13c8ec90d263a02474d10d00b623a472285db27de415c2998a291d7523a602d88e90bb60f4472887430bb244344cac75b0b162652474c36d079a119c06b80d501a6016c0288fd3220e392c0e992731bd64abc74788e910620f0c30f90f891d301e414d80e70f3d179e16e84b10c1e3804030805b1d3a3a6c72083cd0bb63a7a16ec5b90962183c700821b00c2016c0e482dd1d3a3a6c23383cd06da3a7c2e985e711d246846f148e98f26035c062805b00a2008c03c80e500821e7c15382a109463a6473f8411011e06340c894f71c5d179e02d80611d3a119c06b80d510620f0c30f86270db23a9216ec4b10c1e380410d806100b6443416e8eb123523b1c8d581eb0b1623a402d80611bce3ac42f38ec10eaa106c22a95db143a273c14a8e8b059e25a28d5c74303d6162c8d085e70eaa419a8d0c5d923421d6a8d4c05b00c20f8c4748ec0a343035c062844509450f6e030805f0e52194a16ece010c1e12c410d858b03d6443416e87550bce1aec1ed510d8046005c2e9857f0b0605047e942dd9c02183c258805b0eb6176482b82dca20f017402d8e1d079a388282bc3d72a150b7610d858b22b6183c2588e010eb614bc30d874120ae0b74505505780b6419c75d42dd8436162c8ad860f096238042dc875b0bb23f4c01180170a5e186c0a0874101aa031402d84af05ba415c7f88e62a0af0f343468eba9fa7016cafb8e06932b1d543ac89950bcd134602e805b1c3a0f341e88e2109a238922dcc4b10c1e3804030805f00b639cc7368e71079a0f4473a8e7b09a3174c2ec874320ad12c6700806100be134425883e507d216e48c48fd3235246bc3a195c7220e176482bc9950eb516e670085b920ae44348b1c5d90ba61d6a886d5c720af16e425883e907ca13443078e0100c2481c82b9246a20f008c00b84dd0282160c29b50578e86419a823c7290a2516e682384b107ca183c06b80c500c252b42dc504789620fa4268904700c2090c8b150479c0212c41f284d10e86418c823899581ae03144ca504780c2411a7e0c27d012112c6268860f1c02086c03091fd1f8248ac1f792310e86443425891070baa17743ad806100be4684831824723ad12c6030922b08ba017482b81590961) (q (ReplayFast.packedGroup 6 0xdc25881d303a23e9a258c5a500be01449ac87a90f6221ec3b684b1222210b42e390d9224e446410c853d0b2512c6030805f00ba46d488e82190b96124625585128907249c21e80b10a6e37c426b8131086e1ca448f866922c61d6c2ee911c887b04c421b80b10a2a07dc08684db0922245c98c88b91182201c44185bd0b7e162c0e98a490ea215bc2b187a911e2244c3dd930311f605c49b388fe826310dc1c580b10a2a07dc086812702a6071425885a5087a14dc4939319098a22fc9ac88370f5224bc2418a75123619d41fc80370261120e25881f702a602c428a843d2632230444188bf106e249c38885a5038a10dc1c5821101ae031402f84a1121615b42db858b08ce456c1ed891f0cd20fe447391b4887b12c42d281f702a607ac0588daf00c2017401280170e761d040a2858b0a62144c1d68df10976261c3ad843d0906170c3d244b183ee054c05889170a6607dc0a98917038a0e2c0588515021a08440128017124e12441d8890f26b21ec443d862109624bf423385930b9b22e42b284ad0b99188638b871b2b92247a258c0b103ee054c49388e5038a10dc1c58515021a0844030805f25fa22fc45b883724fe1d8c3af86c508d20aac3288f9b123e03ac31083f8892329540fb443783ee10dc0a984b1082207dc21b815311ca124407981c50422116c1ec810d024e034c02d93591f361ec43d588530faa125c0fe8201031a063c16495db1c5a51e417d443784220f6402d8437237a576c71f805b00be25a471e4437886e08441eb83d9016236bc02d84d7146a17746f38deb1bde11244754deb8e861d6c309868c9bcf02c42ee84d704220f5c1ec805b004a005c1d78deb1bce37ba6f5c0c5002e029c36088ea9bcf009400b901f075d28d61ec805f00b6379a4b4c2411c7510de10880b103ee36bc0938a35086e4dac8de896892e739ec74a82411cd125a61ec8025002e57ec3a18973075e184c4b4497389024bbc6f64437816208446d78a3509b637ac21b897307461d6c3a091bd1bdb0f6434695fa92e710dc6f5821107b246f44b4c08900b6576c71d82951c7e09f44b9848712d110de0128017086e1ae41d74deb83ee08446d780b1146a2956093936a946b02241ec805f00b6009400b83ad1be228d421a911314aa379e71e8e3b2bb6090471f4a558bba48d251acdf1004a005c1d6848101a6031451a92bf0b1214dc10487432bf528d60128017075a37c42284a1da65e16fa508c553030923160e288c491df0354a3147a1838a04343d087ab0faa07f40cc94631ead23b606a80c514de090c16f91428f432924a398a108b8708441ec80b103ee04342e184db090605240128017075a104401b805f0f521e342dc8f4304863cea2e6c8550999170e10883d307b23812276c5c90eb502c63d0821101620f641ee83d30b8648e426b805f2362035427685cd0bd623b495791e691db017c12391b08b9b08441238ffe8b871e84058821109da23b42e185cd07a60f7402f88ef0f4202c427688ed14a24a9a477d1a51c163fda476c21107b20f7406a805f236e091c7fe47a181ae031425380b104220f641ee805f11dd0c462b794270f5102c610881f7024e016c18883d5079e02c475a87a10c1f035c069806100ba009400b85110c1e0eb445085a28f43084418883cf07aa016c0588eb503ee055c26b87a1124e1d9c2f5805f00b639d406a8e63255e3fc23d0c31103ee055c093851d143902c60fb831102ae08443d080b08c1f018402e85111f92162c0a2860f0a2e147452a47a180c20174288858b0b9e23b2058c157079e0434093806100ba016c288858b11da17349b58595146a39140e293590f521ec43d5878d10621f5405887a0946b009400b8a6f14a21e944c383ac91db245c0a28523124d1e96093805b10fa06dc47847a1879e035c06a805f00b639c43d0891f0c4e1b6475e47a181ae031402d861f0786128c0038371082216e475984331bc902c602e80610a220f3c069805f00b6009400b80b10776247c7ea8729121e143c28b851d0e1207f44938653031a063c34185e9076238c2188c1f7021a0844093805b06221e8472681c50f4a116c1dd84611da2247c9ac8ecd1faa1ea451a890f0f1a3adc1c88043121616e42198dec8f4b0c4402d81f70f42393402f8e7704221e941818fe31d5923160788f9a8f4b23940e2805b00be39dc08680d5018a014446287a911da4cec07980e501e23b446f68e9114de3adc1b680430f4a3a0c14382da91db017c02d8e770536576c74847a180b608444768ed1079a3adc8de84d703ee049c3d04de391062072188c05b042207dc06980c502a639346f18eb7079a3b44188820e9bc7016c0fb81531c9a034c062820f09ae016c0fb812702a639343d0c7a1133637c23d0c7a10eb536beabd81f694df035c06293fc8907009400b84470905293621684a29493074c9ac4a35804a005c21692a111420eb2513c27d011928769b5890e92470b3c19d836891db571c188c5cf062123ae9f891bc89231694248448389b60eb2108c2112bb6402c030913104864512221c5d323410846030805b03ee017470f810d04223b0c2218e4702a607149ac87ab0faa120c4758ec10ba6248c07288ec9247174c2d2805b00c2017470f81c502a607f40cc88eda342379a475c5a500b6018402e8e1f038a04340a993590f56) (ReplayFast.packedGroup 6 0x3b263a18e409d8b1c7c363875e92d325a437482410c553afe392864c9d7b12b4ac04ea580660bcc183c4bf0e1d0b8e17183069d1b03d49d54e8381b2083a73fc4a90e651dfe3bf92fc9cd30d146654e61840a49e272fc3a70c35393e45d93709c8f1b1ca7a4e2383ae037a710c84311724dc270ec1f51439384635587529c1f0ab416f4e0b91721cb2702c1f115ad24f600a893c9c0700544f84e0183ae08326f8c1f521d537be9c287609bdb3ef480185b1200d37ae29395a29bcf0394a194daf8d76535232ec1cd266d16f607785bc804b1974012404381e2010a538c0ef2b8929be075940294a3074ca47419f8672067a16ec6bd05b928fe01f8fc0946b1594aa44a2d839e56c2514c57b2b0d289e234950c943703a4a124a01856253ca4e7c56329c92656356949c930f03a4a2e425f8546097a468c0f311a1232602c88c891f715f447d48e78af2239a110c2210475134622c84d08907075c241443783c610da4bcc1e3142116e601e85b8895f162425749698cb6539a4a7c349260d24be0f492dc924f15f4981491f823651d248dc1dd288d245e07e940880df040403748b581c622d2489c6b929f915460f18550921f1d9cab2490b8d6a25e22f4c1e30bd123fe15a929491f705f42ad48f182fa23be2ac870d066123b623f82b901bd23ae4758e61048e451a475c24104863a32474c07b00fe12ac25a85471475239e0be84ec91cb4a3c14048c78fe20a02455c66104561acc50047a5855e08f23d0c113003600bc1d88fc9075d1e662fa86b90c2d1db6a5d86a08e2f0bac19640a981fa02a2334c47f03d2168a310c2172b4d183e50d833506722d822f3c5650ae615c45c045d595fa15a454242e385c6231a2e6c10105bd0c1e1718ed511563b6a171c30705c5170e33f867d1a811706aba86e88aa3048c2a845bd87da16d424c455581ee51fa29ec047257113b625a855886cb078c1b2419f8ad2067a26dc70f2682135e2ff803289a30dbc20983fc898f18e4ade44b1824615549414483834a49f2221c0ff00e510f60ec9272886f11dc3cc43db8d761804203869e877707941ac42dd84d60a3a108c6c70ec223743ff888b06161bf431541f786da116ca36878f268a0ef2098c10100e5035e3588606804b1c6c2f795990e5d005606b80c500ba07dc1088015004a04c41ee83d920d6129c0128015042207dc02e813107ba0f4c82e83d920d629bc785812705ba408c0cc815f291623c216ec13107ba01741ec906b07a6417452885d68263017402d81271c460f541e78e211c3a29447d6860e804b009402e80150422017c09883d92b8e40ecaed8247208108662c481be8263016c00a805d2bb6385c02d805d00be02c670a82411c25010e0cc8a26804b005410881f7004a010c1e980370ba6171c2ec85db0b4a017406b80c50eb6110c528901d20be3c14075815f03924f1c16e4043804a00546d7821122c6294426840259b5e0054012805d00b638848b39114804b0054108805d07b20094aed9040804b005402e821107b2017c123903a802b084403080b1004a00541e983d9008604c41dd8a710b9628fc0e98218877704c40588daf042200541e983d907be0094021923d0e86017c8d181c5048e08648ec923b20c617042764131816236bc108801507a60f641ef8025008648f43a181f702aa00dc28a81270a6e4c6425988c109d2220c2e18130808702c488880d7018a010c25343118b0a13a2021c1f7002a055410883d3004a02c406a805f0b4a171c02181c501d608648d3824711da1e8210cc5a503ee00540aa821107be0f4c0588515021a049c2338a4926d61ec4299890f10f6249c2c985cd0e65010e02f90d111de091c8704015804a02c40fb8daf0422016c00a81530432010c1dd84810bb617642e385d306210eee0fb82111b5e02c4012801502a6010c4e785d50bba1d6c10881f7002a054c01288e91b5e02c410c8a288623393c72283d1132a0eea10cc05b0e86179c240911107760f447224043824e035c06980c5008614dc25984e90b0e161410484a1139d005601280b11b5e08440fb80150432010c29b4219824e034c062805b0046005c25984e90b0e16142bc820911e20614052887c8087016c3a195c70bcd005605880150a66249a00ac025207202c428a81f7021a0844093936b121e1ccc45c8855002a0f3422d81450b4a016c48985951d72074c81740158162145481c8733117e20dc45b81f7024e4dac487871111ca0434108805f00b601441fc836d00860e4426383951216246c35f8719002a458c73a4015a4fe086400a92d1149251cc3b14025816236bc8b38024828b159425684cc8263145408689170a6e16f426285bf06222922012c437016236bc10881f7026205140aa8025024e016c21e83db14a2392c9b591bc887b035c062805b090646f42538e4a87b7055401284db0eb5009602d8025002e0ec41d68df1096210f42f983da89631d0429b84838bb21774725443d80be016c1dd843d0c4a39d48888e3c887b28b4095894e8777016c76a91111ca1051605883bb0a6236bc05883bb0e7604c421b838b0a2a018402e890f0a66245c0a2856b0b16144c25584cd10aa21fc2df43bb91ca04c421b838b016214540fb810d0422009400b89270e2210f41d883ad0a6e188497e88bf116e20dc24195c9123e0ee41dd866907f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a12b21c1b50eb55906643834b187530d61a48345186958fe3ff88dcac7b045c08c870eac771a0c3928652ac4b58948ba824b1d0951ee2c4947aac734a0c0db56378afa155ab1ac20f036d58ce172963184624b9ab17c2d32bd14f4635e93d0ac5b047428752018e864802b15c3451c8d589e24496269b933724a9154cd89125332b14c4c30ab1589e3569522a7a30a4c147809727a1589612482531cd9587e3568fa091df17d435e826b0d42587c0be857d11de24bc197561fac3e588e35e826b2c430284149561f8bea1af413586a10d4a11e420783790c35393e7278a3086bb0d749e1561d88621d6ab0dd27f1f715866394864eac2f143ca2c8508ac2b00544b1561382fa1572b08c6e30ee9583e06480c706b158366ba85671a9d582e12e960984562252b03c6710dd94e062ca8926892f4e0424b5605a3a63ab4123919aac070c4c17b5601abca1d82affc83d109d57eeafd85650ace3542afdcd770ae2356aafbc3952bed57e61c995f78cf255c224dc49d0936037aafac56518dd17f6394870f09af17f426b55f382fa0cb23bfc7190efd57c60be89270b423dfaa0ac33b282957b63398d9aabcf33fc19d8c168a830fec2a0427f84fe0d82af0c7f1102d577625e85fd1fb157269c08492ab8f20843c555c586260be2ad8c313259556b61cc83951a39569e1cc83951a2d558eab188a2ab470d241b0559980ce096a43bc0c110ee164aac3c34918dd475e19d91d6aaf7027c10c556582d606e2447c67900ce223cab8555d8a62266a4f0c9e10ec528762458a1caa930b4caa45555859a552633986e8aa8f0cec8a3553f82aa410aa98c56b236d239616788e4aa1b15ac2b18d74aa1715ac2b18d70a797523c3764887a7961bb23dbc7b7110d53f6167926d29ef523c1b054f5aaea1bb2a79c0ff037d53a616990e6a9cf08c431554e5827a06fa13fc8170fe209faa6accf906763042a5dc7b3103152ce2c3817d2a7d20ce41983f8911f223c41c83f8a95b1434287847b0b4552762448420a9330af4ada4d2b8a4a34aaa47c7791035134e2b284ad05f6186c09384d2a9030b2c3a9929d0ff20d04a40827ea86b50d42db548b820e083ca43c0db094952161a0948184ba5282a3fc2d317ad4f1e35786630d8e4f1a88ac33b03f244543a95475859a1ba2a39c38b20cd21a62c6856b0e321464a4c886911ba150c98b816b06821c5a454c2cf115151a609c82faa8bb0e442438517288f4bfc0a2485790d2215c0a25435910622b2a19c04d03793dfe1988f7f0659509e16986e8a84b15c46b0541985961ba2a0ac2cb2bd120ae421882aa8130af411b514783f20da26b7d1471add50162c58540a807007401883ac9adf35bc2b685631a8d35be6a485671add4ff668a856d1a45150e2568542a7df4fbc9c553f18a3214742908ae4a7df146c28f8d3aa78f0b3492b42118e4208429d5d40125494e869d08ceca7530b2c1b053a18a4633429cfc56b0aca33da9c5cb1915da145c58353738102021c06180d12a61242600a8908a66f4c4c1954f558e223d52997c58709664e7a995c1db03714c96196832f010a4c4a911c083010a0cba880d325244616d488053258b5e16b487e53198b62479a913d0ff244216c4913531385e20bcc019530f841e06ea986c48f24d94c0e0dc81bd01f2083a977c32b0d321c3a097c12f265607f2960c2f10bf21c3a94ac6830e9549ceaf38760a4cb17e42f995bea4af532c9b8524b896614c427152499f720d24af352459086205c1b444db80660bc426d4f5789663d5a051c04b01453d5e2988f569b1f363c2b385631ac5363e6c7856d1ab531de63b834919fd48fe91f8d8f0ad22e9291fc5630ade2e7291ac06702d148be24385b6a42f2d8c2b18b64a4171c2c1955207a6e64bf2901c579096a138c45091fd86f247ae02783aea3cb099c1494fd98e521c3a2d9c7cd2625169e1a48fd90b66169c8f1d30f06c53f661a492791fb222dc2d5930ca3c347842b6856f170947866ae8575173d47761a4929ca3af0b2c94e51c99ae6159c6a651bd98ca158c63351b7980e158c6044b7f8ace2dfa5c6d1b70ac615a45c651b79ade15bc5c551b38d66210a8d8d55d111d46a62b991a8a35f06bc14951ad86763f628d5c517072a13328d4c5650ad62e528d3c2370ca546864428818a2b70e64a6251478aca15c42b58d52a28b1c9c3875143830a0d641975039a072223a898c5711135449e2b58b44a233187430b83a729d1445640f9388a22720643d98168a2231c54a59485d90ba1edc0b4510d8a3a49e2883c6c51f7123c62be88f0a1f3042416b50e18956133a868c01513152e0e5c190d116fe15b45c650d18ade15d46a44b838ae215ac2b98b82a0c7337c2ba8b60a0bf07d49a1505d86920d8a82bc2c3051d410623685e0a07703f4052503990b61352817d4c52aa9408e1a08360a03f05ac1da40258d62009280ec34918c927e600a89f8a0174b143045007a80214427ffc46d094d3ff639286569fef07d40f78b129fe31ca432b4e059c0a2d9a7f1c0db06b1281e00a8a06939300544e44fd9869239827eac2b726d13f4e01692829f9705ac0dd4fc1897a00ca7dcc72106921d827d6c6f50e593d5e39385089e874bdca4a4f3b844e185a727ce4f11b91c0e38487030a113c2e08384a69e0b050c28844d38716134a76bc6831f95) (ReplayFast.packedGroup 6 0x1562ba7c58709d15d360cc973aae9747cc3129184a13701f403d909aae93323c1a58c42ae8f49ac1a19310ae8b5d148a991cb0482464aba2d745049e09148ba5745a27e092489657438b0a13aaba0c39301ad5cfe2f081070bc95cf638a857310853e7e7cf8ee89f5f007c9584f9f9f3e06447d7573b9e5e063c78a5739832a41dab9bd7392e6d530ea6186ecae7319ac33b867d1b495cdeb9b8da90cce369ab9bc6610ce636aab9ac6791b5155a6ab480deae6700e40345071a0e205940ac9048a0875ccc0b2815920855cceb9a8e16a0635ccc0b29030ae6b056c74857339cca056c7095731806a0232b97c11126b15cb6088817084db1b5c13686a0ae575444139572988ee154cadb418783c20c9c0c3572788ee56dab92c21f0c7608e2b91c53903095c8631a870eae3f1f5c100571d8212128ab8dc03500d15c6635786ab17e15c5e06380db09455c4e0458aa4ada3006cb8956a985ca0c6a6fdd6d12d5237eab8ac07d00f63c42b89c02f075d5c460a98eeeae1f064401f808eae1b040c039570b8d7a21125d0cba1151607e45b454218ece17aa913c0f3284144068809226ae1317cc3418616ae0f087c15a8236a6eb044c9ba8150adbf5b7c11e811f01b20542981d30303b206e2b82c0ff041d45863638e470cce0b4c46f916111c55c0e15993af255550e61ea9438ad9f1ae4b6757018eaa0a3ab7fc40920a5410615e823c8b2f165c8208556adfb14842b98f54ac271d9cb0956fb903e0d9ab7cc57302561352b7bcc030cfe2fa242ec85d09a95bd623b840ea0bb0cf482e56f38e1a1c1c28656f1827a2282439c59302e21eec43956ef8d8e198c1aa557589120e4c373957501ad5bb62fd864eadd7223446f56e9881a155ab73c33910855b9635d929aadc71b0c16c56e183560612b6fd31f04755b7632092a2adb7119cae156d988b6570ab6bc46106e20ef2113c273044e1a7ab6ac5af039229ba3d1c11b12f100de01b87a2ada7074c0a756d182be05647c756cf8bea1a82276c57909d940c60ac9030ad9b17eca5756cb8ada210ab64c3fb0d3d5b1e172830a83f703ac0fd935b00d15b164038318a58b4b1406b52078ad6146490354c3a9861cbab61c15502a63942b60c2e506860c2ab5ec341294558ee2f9806100be58ea4b4c5ef0d56236c46e88df1112222c3bc8968a41752bc135920aa95f1af4a574043807a010a538c45b14e152260a99488ac271c9cb5e547b814251ea8d4c57d2c252e368d48b8ca9b71b0c72f4a3f8d7e536a073c0e7147d28a635d8a28932b15b44ca56958aee5a52b14c57d2c51574e36096a09b7715e46dd53fb81fa4fea3f3c1cd0fcd4cee02a933aa4e301ec938444f80aa574a226c44f0eb21132a44c1c52ce546ce1f2803b00d1000e0ac8a7107b24b440a48011000652224dfc713236516de2db89bf0ec55afe2b38770a5cb013c9728140ad7b14cc3a256bb85a64a72b5cc04f07595ade209911a840b081439756b5856653b27f3cfe71d42055482456b38b1a4c1a987c08301024c3ab58c081010e114ab57c50f2cde1432b56c4630a7e3762b1ac0830102030c06696348e0b1c143838124814f03dc05356ab8bee0e8430a520da41a33842b88cea8b3f15f42cf56a982be054c70b56a78b161792b52c345154d58de0f483568b3f58dc2ae859f03c6037a9fed3fd0ad615c468b44a188da12829c5c3a927155a8ea6b81db03c206eab50c5f90c2d3a0e0648e82ad3f075c941569d83b606dab4dd18504863a6220fc41f1ec15a66019817926490e2625e8388ad2f1c5c0ed8f7e90af215c75e51bf837e06ec09991bead2b16541da520d8aca159c66f510fa21e39049068dfcad270e8425b84e8ad2349fc3778762ad1f1be43b143078e520c1a8dfc0830065358e0418085066135466b18d7f0ada35426b1c56b0ae2358a7e9cfd304e523e647c806712cd44ee79c91bf1e8e09f489d530f818603349875679810e59e2b46c1e906592ec61a4834517615a2e1a2831aad132f6c2b58bdead0f15ac2df56858ad615b466f5683820a083ab14c17b2c515a0615682b30d41521e0639486acff471c7b0827d229d4c6698c90e4acfb0b2c12d563985de58e250dc041143559ee17582f8acf30de40195677846235eab3ad35900121e52b39c10d26b159c612391da870b0e1420753d18bea4f429d4c33b275159be23d83caaaaf1c44aab566d866a0d141b1566b87ca096ab34c33526cd599e19b9366accb10142254dad9b5a3902623c1770ab130d661a8c46acc70d14612566186ee56fab22c3772cb5573eb228e592b9e44b2b2fc6170e1617dc2fc82fb2cbb04cc019565b85da0bbc019538b87424e2a9cec04d2739596606d83caac9f12ecb1b5645ac9e59129e8d3d10d41595e23884a0a2ff47547578247233d3a4e749917f04a639e2749c24904963a4a9f7d3ef15c2149c69153ef8a421464572538b827a5942649c56d2715311e649834b188d4e2e24385bea2a3463c8a882431d4134ae9f7938b1a5635fab2ac3352bd1594e1a283350ec64e1418e5651ab060bec1768032ac9f09341208e6cac9b04f417e526f9d46472c1239192826b161c9378033026a1392b25c58b1c9d592618982fcac8f0284aad4def868a0cd46f7831ca7434e8466e8cf50a2e341a9d0d3a10a3a146466a5269868a49a2b22d1752b9e)) (q (ReplayFast.packedGroup 6 0x25cc4bd907312b625cc4bd90731cad270608192d6937b0d24b31497b92e6093c12882451cd5256e1248e52929b0cf419a8b4c92970cec19e8b2a927f25ec0a2454b886a152cb93493b803a00c41d84937868a5dc2499c4b31fb1242e388929c91eb1fd4140485b8ada2872010d45100410b5e35f88f480430b5c42d802091f349e4979926a91eb16141d196b090fb1d4c40f966c90b719f453142d78cee008606680c3126e278c16b8a5910b6291c47a80212a9a0822010c92b2a8a28e428d8081010600840db88f903e2256a010d545004202040158027003200a443e814091f3020404181b71f7a04ac4ad48f5810e020c27784f30abd21f62be91be90b70b5c43e895b13c638cc4e38a590ac624ac06680c30102020c4f4820f261e0cd40db85870b12049c51c8a230e2a28d442d88cb12161ac4ab9487d8a720b5c49589e314b2034406680c3010606340f882090b46163483e816d13790b5e49b802b004e006401495bf13c6030c16b80cd041e0204041900d28751f7e3ab930e85af1c944f180cd004e0b5caa2853109660544a5642d78032009c0a080c3256203344f1820d019e020401480831c661f7c0a8823706a223d416b8fb7129a24cc33c887d127d23d6068872513c6033c0668087004e00a4041865902a208dc47a874514f21d5c32793ed257923d60678e33019a00a411b87df0032030c95889e3041a24dc0438081010613bc279855f12663a4c43e894b0b1a251a3efc019004e050406180cd13c6083447a89c10186033c16b801901864ac40408085051a1f7c47c8a6d1ac523d606680c3041a02147958fb111ea24ec0fc894a8fbf0214040828d010637cc6fa8de10fbe3752499c24b126529e639280d1019e021c04287450eaa50f2536c27b04f23f124f1c6592c2629e24efc5770eb5270635e943a936f1b0c94d49ada5ee151a4d4c7070e1619324cec6af29c1261687581592089254e1a28984926f277c4a98a789267009c00c8141019a030c10380810106387406780cd06a254b449d8937126623d41a1903702aa3f424a9ce33019e0334129802101a2030cab486591352162c3938953285226744f196551381254e32c8e812a8a54b406780cd06b2008406880c32ad2021c01380190106187c33689b70aba15dc2be820d131a26b44a981411f1126de25d8e809353021c0418a6d0042033406880c3019e55a4125908b06b2021c0428083135242048b8916f0a7e26dc4ec8343132526a601080cd01a2030c06795690496422ca96808306b240440298087010201dc4d49089210e3c3c842846307be038c15193492dad26a606780cd06b2094c125802101a2030cab489a905be45da845c0cf019a0d64042808322e646744d4908aa0e7092c129825122553e7e230956c94bb033c0668a5c9e5315bc19c81f5248929e6a288a789cab4d14b6b4e1f8d7e4dca70ed0731f3e063c0ca8f289bc302040428ddb9c3e38746ed82771bc1387613c827b1cad277ea2889de937b38cc4e349998ade38724a9c9530cda24fa4a6c081010606dc4cc894d1f1226f26b1c081010a3bac77382771dd9277e9bb89de94bb38cc1ab49df9caa29747198e551ac6189433080cf019a00a44de835713be0d1411c8e6e93530c5c4d48985869226129d9c19103f9469e26f83b09cab395453c4e8181a20334b0985a29cab1964392956b285129e653c8a669c670214041940e919323249e48a2c94f319cc53c4e1f9bbe395413e8e7c9ac71964bd18e1f010638cc0428e810e52358c4e393b3062e3aa26b1c0cf0052358c38591a6a767033c06683569c3f1c9406780290cb208dc329870b019e00a411b8e73010638cc0428e81019a009c198815106a2387c754831727655e8e52e86610cce298a536c4bb0abd297652e867314d9446635f9118af431afc30a579f96d6391c5b4579d99da15bc5b04b51af3a15a42b28b50af3b2d4c2b98caeaf375e6c65b856f16a55e6e2b4856316a9485e90b856f0ad233dab32d79904ce4cda2ecc4b5073a108c2ec9664af3300cc0c09324af2f15b42ba8b54af2b17d4017826b05e652bca15833108f20604207579384d60b74bc8c29301f60292abac6712ae958061a296012cd95e3e19f856f10855e3623c9410af175c1cbbd57898c5a5e2418452938d564a4abc4c77d1131217e413885ea79b4f34b6b5787876e1422411c82710455e162209012a24303a4b6b841522415e0e0e89672af03041414a577f81de46cabbec71d04095dee3469618aef31af4bbbc5fb0d41539e39194e6a09b464c826830323f54bbe19485e925dd5dd608a8978a0af0cd41a1926b06c2097482b577386865dc619a929cac5b58b4b0b576f8912548a829d0532edb0d942ab5201a40248e2a62d4c51c15505e00e9416aed70cec1b05769857656d2bb3c2ed05ed5d9616c93318d824cc2bb1c6c10c2d5d8624486ecaebf049cb24575d8b0a0e8c27156b588fe5ad2a7ad4f50c1923ee20488faad8f0d2c38e95358cd65b1ca9a9370aeb70e442b897598d6219d4817568d83c65a32babc4bb07095b1e11896c692e725cc89cd139048e090c8a65139a27209348c04a3197c6391c5f2412f8b1a28c2053c10d038a04ba022c045014d5d569b5857f0a5e5d3602784e286330d2c1728318ae771c74aa55739ae9a5ce4b9d57538d7e1872ba8c1150232) (q (ReplayFast.packedGroup 6 0x1912199d4e12366094c77996dd1dfd047e0169429028e0abc08f414b80263b8408584f3297a052a0a3c0131dc2042c0178147055e0ac41568ee91de23bac1e5861f2b4a098e3d68620828f004c77080bf021600bc01180272852037c45e91bf01c2041477c8dd51dca05640e2814726764b4403d80010f0e3b8c034812102460fbc46c8efe823f5a94a328f0082370abc15440658f8220443f582170606097c165834e8027004c0328f01057a3ba400d80c905663bb412393c880cb0dcc009811b1dc601ec08f811d017e11f477682af1dd2098c03281311baa092c77f83330c7a3bd2199cee900ae11a49ca80eb1f5e3b92032c263002611f477682af1dd2015c08d8ee305623bc41568eeb062e0474199837300f602fc32593950c6e3bd431381311baa01945634637802611f4776811b05623bc408e92e32019098e08d8ee3002611f477682b11de20ab47758317055e3ba410b80bf269e098a23ed0851dd211f46ea802d023a047c1298eff047618fcb90447d80260324a2943738026037408d8ee30046009c0e181cd1dca3bc42218a010576457c6ea4013804e008ca14837301be004cb078ef086e7032c1548ee9210a503a009c2a91dd2015c08d8ee300f602fc0e6801305fe0dcc22b847d08fe11e43cf8ef51dfa3bdc41f853f119d0dce00982a91dd2047c08e802706e618c477f8375a85209241258eed237e37521b9c6d900250c161238dd485ff008c013942901c252b406f84731df1004e011802728523c0400980e1295a037c77c84712019004e780811b1dc607341548ee900ae01ec05f8db122e2192c3ce93470ee64d148088ef50c4e18dc51383c31de6004c1ba837304660c1417f95c11dde1c046ea88b707ba0f7c033872d1df63bfc3a18b20a2e31ca408f811d145b17ec387464b823a046c23584691dfa4b8c77a46458c8a192c38740bf817e0a5c154c02d046d0a6e0a792d32dad088e1ec91531ba902fe77482a11dd60a9c77896b1064e00bc013802300364c4c1548f01005a1a6405f8efd097e3a942838124817f3ba41508eeb05523c0434d8ef7054e3bc4b5883271dc60c5414d8eed004e45c40118a011dca088c77c80bf0176042c2d8853f145a1f0cb92c87b0b255ac67749429054e3bc415094d71dd545c677482a71de20a5ca14835705523c0423c8ef708fa3bd41b8847f1dfa0a8477582a71de202fc0858315064e3b8c29f8a2d0f8620fc200422385523c04a14847322e1087e111821f00620f2c23a86a6a69307249a456a588be11a42328ef91dea3bdc04388bcaceb124c2089663a5524b3629c85928c4b187c31292cd1dfd4dfe15f9365a8520d62937c2b326c949168428eeca25703ac0b280689f5f110cab58dd493d74dfc774444f889e0ef2037d12b003e3ebc77f806d003e01bc776915d08863b94078837f1dee01fc1bb8ef31df21134729845909e63bec2da83e1092627ac4268795038a14147704fafa2560dfc1bb8ef31f5e3be42268e5307c62b7a7d7d12b02063eba895c47b08863b94b3784f30a0a3bec770926f1dd219243208f011dfe0084b31924522563be2922c45f2489598ea148297053e598a895ceff004250a408193b9225549160e28055295a16d436f83eb248a1262b31d1bf1dd959563b98620ac4b13cc77d55df854e1f6aae1c853092552b607780f3295937866f08492aae701f403f8eeb0d363bdaab6c3cd286d50a6a148dd5018e01caab5cee92ad3090c773554d866a5d1aaa2c5fb0d36193aa70c0f101da52b677284431ba950f63d88831078150a606380d91dce0934a07c2df1dd94fc61298eeca7df3be4084824d1dd94f269588dd4a78304149ef539388b24e3e1b783fea1af116c42893452b851f6e0e880550606002c9a3876f0fb6003c119400b8012002c86b52cf852e0abc1588ee91de2085c18182330f5a4b3a746c6e31d194dce78080dd0192117c234846b1df23bd477e83c70bf61db42ca84a6a69311749c952f384a63bfa937cee70482422a922c851109a1eacb3a51bf80b6040406f519d838e0a743ca517380fa0a8c9a3517185360a8477693c11dd545be06480cb0db1457614b829905360a7c7758ee92e4a3c028a9c3cd2b823bca895cee7049e3bb2845c1311dd942263959648a10f03d437284988fdb11a41e042a5854a09843f686d2a10b090477350819baa0934773507d849e3b9a812d60f21254046282900d8eba3bf231bc62706da11a41e146318c6e18c2800c097037d3fd67fa8eb707b248e27fac3cd07a63b42695cd2b27de4fc4294852315fd3f6629085271af13e8eb9c8fa29cd339a46864c2f985e31041a58c8c985f0d241a28c2e9f8b5d241a4834518613ef627c84ef0e1d2ec65d88bb306962f1a7d8c4fd0a064c7a7c4d0210b5a4092795d0f51d2739040ae90189d0330fc1a58c8a988f15f4623444b8b12112a72cd4e31fe9394e7299001082e3be2729c41b08263bda70ec45b0b6a0f5424c4df381c64e3a6f0d15d109d358e0e592d126b129e607783ed09324e8c0344999867a2662531cf9b089e00441de4a5994b2454c8c982431d45296652c824b048a396252cd12d04a239b2195c33103c20caa51cd62524dd28d6b528aa894471ad44214a1d938e27a6861824b1c75278e81395df21b1271e12882451c7925ee2fd8ffc92e70d141a48c2c92b7) (ReplayFast.packedGroup 6 0x4aaa037c00500de4914774406f823e01bc6ea8ee727de01960058ef508ba117c77e8f010c9202ba005c06f08b611a42338ef91e02002c77e400580ca3ba40028ee1023e0384064806f1baa08f4773824d04a23bb477f8109020a190477c8ee500063bd20b9d31f26f5052e2368a4c828f15340c2411f823e01bc840411f9dda01944f5411babb64ef2032c06f00c902fe14f934680df01bc77f907d211501be0378f01017e3bd4263801f00e102fe0378f0102623bb48ae970d1df252b42218ee5000a3b840e2805508b602fc77d811f2e2257047798ee7028e4d1c9a2811b024a1894774414780fa3bac1208ee90c7608fa08fc4431dca0014770970d1df252b40988eed22ba116c0e2811f22a6298a08fc1311dda45740028ee12e1a3be422d84431dca0714a56800d22a6113a05fc45b038a056c1ea8147001a298a037c1311dda01bc77a970d1df2047c05f414782b60f540a3406fae1a3be422f86c502623bb48ae94ad000a3b840a58ee900de01f403f807b1dd63bdc7718f830c3e1f6ca498ef080df001477081731dfa01bcb124173ae1a3be4a56845f000a3b8402a81311dda45742218ee5038a1e7c43d86e30b621dd420881732cc63bda0b9d70d1df25704a71414b8c82087c11d4005800a50a40a84147838a113a092c45b079a502a08fc45b026201cc038811b1dda032400e882f053e1b8c11c88790c3e1b4a08dc45b00e6570403880c91de600741e6836d0472187c1df40af9f6208ea036c377098d0196ab48dd480271af414a400b9baa002c02f956a8017004ca14800b05664f5a009c00500520064015808700423bdc77f84611dea18e4adf400ba1023bb2002d429004e008c01780051dea0194771800b08ae11a4233846108b63c0477e8ef71df2154c207843709360af41598ee91dda5c34182400b80163bf4057806d00ca3b8c0028ef500263b8400d802302363bb49f08ef9023e3b9400192e11ba9047e057811b255e3bb208dc11b017f421477440af82363ba40028ef500263b8405f80af023e3c0431387db1de20ac492240af81ba046c774800b1dfa001477a80131dc2042c05794ad29c23be4776814705660ab40a78f011dd61ebc3139654823f046c77480131dc202fc08582bf05723bc477581d106064f3a08dc1251dca110c6ea811f0c3e004c770805505520abc77694e1017e0ad4775807d05763bc40e89347268a019477181230242001477a83c10e520f7c08d412585520ad4775807d017e0abc77694e100263b8402a82bb1de207449a387ab0216006c0a480711ba9046e38786351dfd01b6011802728520384a5680df08e23be2005c00b1dd2004c002858b00ca3b8c091802d208e08ea005c0131dc2002c181814b1de1002e8428eed000a3bd40368f010c4e046c0098ee103a602fc085812500161dba0a5d0851dda001477a806d1e02189c9b2811b80263b8408582ad05623bac778830304c65b4a036d573210a3bb415982ff00263b840e980bf02161dbc181937f1de101960368ef1004e052c7768065004650a4009816b005e006c1ad9313023501b60a5806d1dd9052e1198f0100263b8403d80051dea02fc011802728520acc17f814b01be46fc08281091baa3b9477c815908b629aa0a5c2331e02004c77081cb00f6001477a8055017e115c23c84730f3e3bdc77c883106e2088c1de406d80ca53840368ee900263b8446680051dea008c013942908ae116c06f8ef902060c12032d4e104663c040368ee9002605ac3828ee10396001477a810b28520afc15c8ef11dd60c0c18b8065029605cc233845b0a723bf477c9363097e4d72119c06d1dd2491411980051dea01b4774862700263b8415692cf1dd508ce0028ef500da3ba431380131dc2042c0118027285208cc07094ad024a037c77c830308e211b47788efd1dee5034464423380263b840368ee904660c0c9b28ef0846700141198ef4824b001477a80131dc2042c011802728520384a5680df1df211c42368efd14a23bda036c06d023d046e25f812480db00b403682bb046d01b6778806d1dfe18d431d811a846711a40a5c0131dc201ec0e5810b017e1dba08dc0051dea3c0423480131dc2072c03d8055017e042c017802d02363bb4a7082372e0e4e5406e8eeb0f760c5c0b985390ed901b6009800502d6196403682bd055101b638289a90c9a1c24092400580263b84002806d1dd20c0c778814b1baa50a41ac82b11f9901b60a58dd500da00b4320937b27e23bfa0a5c01b00e1051e0098ee10046009ca14814680db00bc03683ca828f51040848ef127720c0c774411f805a08ea036c00500263b8405f810b003600b406e80cb08ae11ec23a846f04723bf477b8ef91dd2074c03f94ad06063bc47cd92b1212637540ac8ee4800b004c77080bf0216001422b847b08ea11bc77e8ef71df2074c03f94ad0edd001600d80051df2047c0368dd4823f047c776802f0796091c774864125e5047e0028ef9005e0f2c01180272852051c08488bd24de4ef49b94005805e0f2c30f80131dc202fca56834f1dfa13cc77d806f1baa0ccc0a594bd07da3bb43d792d1023e1dcc3c38ee900d20014119406f888601bc0ad8ee486670d3c77e84f30026052c96894bd0f0e0ccca55434fa95a00bc1e5861f097e004c77080bf0216074c22e876f00f6002c7718ee90242)))) (q (q (ReplayFast.packedGroup 6 0x1572967c34b260d354e24784891aa5457e0e1915ea3571abca0c50598d6241625a9c03b16a538760798e1ca27315ac8d55073a0e644e26ecc0e52e1d165e2bb859688c311846ec528f88264e4a83fc57f20fd49be22d956ca4cb1b0c97d525f8212513a922c1d926a9490e04093ba84db17fc136522f81c65c6a467c1b1119d25560d28954a45b01e4b8a520389665d520c5c1df0315470607e978483ef0f340fb47e780b21f9a535c46714d5167e25d859ea37f0ceca7e51bb8ad651728d9c3352d15469e2b694cea2e31694a98516b8bee49922a1c5650a85457e07293b29feb072cb974fad84f25cc2772c04d06f210e41d741ad83c24bc20a3c1e3022a06b40a3463f8c7e3fd41ee83d5079e3ad231fc63f1dca0f9c1f08ec09dcb48ac1f68eb08c7f18fc9164e7f8ada0e6428c94c48a4f149c73f931c90ff148c772887f1102222445d8fad2b2145762988ef4a2b71d0439f925ea2a71c9c2988744a27b1ffc1855137825621722dbc58d0b6d427e3638f2aa01b07d480645e98bd2143a845c1f90a3657f2443c6ad110d42164a782d32a42237a840c71529bd41fe29a84e4a0fb532c39750718d8e4f0a82cc57122b509de38a82769c431c447105047903e568a820c5ef29cd40ee1729532a04b0cf4b5d5011867a1dc2717ce2f084540364a795e520b93f9e28e975a8c7f18fc9214fcdae7e128c2f04985930a3a627e0c473094d3ec6394850e988f167c20580df0b4316846234faf867e022c2ba928f0509170616685c09f3f1c4c38a8d249f231c9cbab870e9453102482984c30282013c0258a289ea31a9434f8f3d85721b62795d5630dcd3c0603e935e9dff013c8d34e2f8bc24eac2f24df18a1e044cb0b49678d8e391cb75862a92c709c41144405952e10145eb4905a19a40d40ac8e6c880b2fd45da959705b20b4c48282f5080a14544b1822f05762f24172938726024b9a4b1cbb512c60d248bb8e87048645024b1d361208640943ed42bbae0e528419882bb090707841ac4405880a2fac5fa81272b2e0b6448282f505a61c9c4b18bc912ce1d0c748914b048645f4b8394a106624d84bb490430976120c87249678e4e584c4ad8bef2e0e07e42b594a106825da41b384ab2b3d258e1698bb5024e0c5419a834306c2205c40c88550ffe258cb09895b17de08bc2b595432d81258e3a1835323a524161698bb525962f241a18353238d101629884050eb21d5409b813f12ce258c42582f50e4e12cc92585fd0e8a184c34444d782da0ce40f78343033e52c4b54440589663bfc5f88bf5152e04f45958673080a2f5c16c81ef05a6439c490820a880b04f4acb8eff165604dc09f896712c61a2426b87250e1e0bac17682f52cb62f242028905031241fc717824d0486427c9bd9082920b2cac2bc94b517de082c5eb8353176237c2202c16b02da2fb42bc855d120a101439e92029dff04dc09f896712c6531c30b861b07421364b2d870f0e720bda77ec3a127d13bee39e875a9def05b4b544ef58966266c271804f075e00bc1bb961695332a6477b8ef49df34c041854ef78a362a5a77aca9917d53bce35c93e89de312eca7f4eef9116539a54cc5170a4a2a6224ac45b09293bb62f686f52ab21a82775c3050e125bfa774d5ad1a520e4c6a74ee78ae24d42772c56d245d000e22d80029dc707140fe463b8c764102594cee316520cd45934ee386760cdc5a54ee180c2591276cc1830312078c2ab4ec39d6a10547594e679e12416271ec01d005a050271dc0c9289938660168031280644641d84dd5809e50c242fc4670b5e0ef442f852a9b6311b42074b5387ce5b549ad912a9643118ca4f4a638376012c0dc4a5180fe3e7a526c1191f8128d6bb693ea93d7531c2a649e9822a06124e3c04b2075255608a81d70309233e07c88cd80960292312c7590c4a545c17d48c9acb61c3a45ec6a5052611e4adc48878912221a417c6bb12a92046018827305720f6a3edc7db102238fc12190ca902309341208e3c8fb7431471d82472185170633986af0d8e170445547c18d7a53223d7c7af0f8227a43ed85b12ba91f6e89b824b1ccd1f064e38251048a39e42d88e748f5f1ebc864916b0b6245a23d7c7af0f82090c86c85b123751f0672885b11dbd1ebeae591b48f5b04e4a894773acb60bea1d2d5290c310c461d283108edf07bc1b1881f0aea1d4a3b6c1ef2b411cb60338ea28e0b53dc3744701867a0cd45a942778ae609da326c57316e509de09594de846708cc7af8f3d04ee3d42325cfe70c963e440b18e188c9705740ab8dfc8c8b3b6476e875d1d5918fe7fa83e51d8518f636184a28c6f41c4795463589665d72312c3a107521384b28462185de04cc17d454d8d82186a24dc6c52d9d11f61a493a8889f1af4bbc828f0d8a55e21dfc6750c190dd619d89be86e71af413586a4869f00cc301827106090cce09f9512860b1024a2b42ff827e0bea15fc6c32c8d0af622e81d50f290ad615f94ee85530454b7040bf81e202fa13dca3506920d2c55c426388ba03a420a853f02e21f0c99c883f0f220ff4003808e846708cc8e0827b229908ce13e82792279088e3ab81be843f0784b4e411f81e65182057c6d908f21a92037c40300cb1aeca46400b8872549a002c06f000a002c77a811f01960324061942902125a9477c8f0100ca3ba41ba8eff0c72) (q (ReplayFast.packedGroup 6 0x2c470b401581aa378c0698e03255e031410381b1034a06344fc89091392018402f805b00a200547358e731c52377481482d1058e01ec0e593e50f161e5422d89ab0b9e44ca00ac0d51bc6034c70192af018a081c0d881a500b625f41208e2d002a0c0c8498e86802b04440e5805b00c23a2c00a814f05361ea43d888eb269e20c45138e970d36376c1308e7c92fb03546f180d3255e005c062820713f2272402d8e5705a60b2c18988450d7a25f2701c90901aa017402d8f8d1cf24abc70182412bb139e60b1815d04863e2a730c16302ba3e3a701c05d00b649826f1d5db1212017c02e805b14d31f6c821816502b640c41208e1493f324244e480d3018a017c02d89f9041e07e4aed87da945f38fc80b815d21c92876484805f143a05748a5824322f9287602f805d2056090c8194a0b8d722112503ca1d2192394412190d8940b0354062805f00b60b7c4ad49ff85d63dfa4fdc45b077927d629c840e9357018402f805b1cf2119c739499f80be016cab4498b81421b0c14a497b9bc60d9a49ed32d1fe9192e3588e7e8baf1ac42f792c4899f07240fe402385d657ca00bc97b1392017c02e805b002a281c325838b0bae005c4f6893d12120cf40f7890520323a4c4c583031cc1005e00b890900ba016c29b8636802f380c4cf8127140e005401180171212050429094d91172201c42a84cf1f2a1d444fa9695270205ac4d593651315133e40388551f2a133c4fa86ff2d2a4e040b591b31355175e325838b12f6281c4e480d3018a242410782070bae27b609e95672e9d175e0f580151c0614844c585d7235a58522ebc38b2b9a27b436185d7095d192e02e805b13f6192c31b89088c9725ec50380151316272406980c500ba016c0f58909040e192c09e805d12121c7402f8e030a4227fc97e9049231e230c18196fa93ff0b0cab749fb93f607ac4bd8a07002a262c38e89c90a2a4bf4461881f1172215406980c5041e081c2e589ff1c0605144fa89272cda26aa4ffc9fb01a60314297820e93f700544c589c901aa034c02e805b12120d641a48984933f017402d910f121125ee4cf90d1209a19644e48015140a27ec355897b1f72237c3bc942692f7018402f86c50d8e25ec4ff49f18d8a3caa4cfd0d101aa034c1ac89c9018a58ec16f8a2f133d27b64f68a0b13e128be1a49572933f017c4cf8a69069228baab9c2d3238d413606a80d306b2272400a957300c2017c4c589fb069258ecabc904caae755cc00a8a04aaf35d2c4ff5573abd600544c589ff0cb64132ab7c05f00b6573a826c05f00ba4132ab6c5692dcd55ae417870929fd55a61209559849a39daaa1c5ef0cb6181aa19c04f286554d61359501065e1c2c0f492dd295d526638783292e5526a638587070e1a194ca4c89a885731a7c35282b92e553256a9a8c950916327aa9ac487091e32aa12ac66104a954ce2c384eaaa631ab4ab75529ad4208ea960d2c11d4952c61a195349c47020c71145c3a96219dc2e186811a7d52c6a5897351a8952c633985c2a4a736542c68d9e9e3b11d4bab446588be11ac2329252824b52c4092454f80f201fc78e43858a9e11dc1c2543da87a4d62a93c2cb05a63082a90c7130e2a360aa8bc57f09d553f61a58c9094d701ec53554f7885e5872834c18d12f13c2614887550bd5130e26184c10065399e7848e671e0e106c83454ef86920cf49a154e388be1b8c24c54e1a8c60374a4f54df8aee1d9c25d87270b2a4ece9d9850ca99f1d9c29985e0a99717d49e7d3cf1ea1111e2239012a9930dcc23c94ae85431ab41c9949c84c3085c1508260a98b1af430182690d4152f61359382a6f31c449bc54b1a92251b2476c08511d952b668d8d4d072a35929e9c0c701b6129a940d27925023ee295ed3d325793a3622f8e8c94db29b400254ab86a64c4c7bf52d3a5a63fd2a4fc109094d4efe23093bf2dad30166028d690d6a3072602c6b30d623012a32c4792b6d518635688b0845309a4114545d881201928ddc58d2375515634587989df33be41b154538e261aacb73544d86865154b195431898e1a7a944c5310c690c6e403886706361bfc94452f7a5ee273aa14c6ab18d120161a18804a46b149491a5419ad02518aa07cc410d6230e2a06c48b0dd934b65ba85691a5916ce1bb966e833f16cc0cf540b8a323e52335c71b0cd61cba89cc6750ef644e2933c0e924cd500e950869ea7e311e420753ef83de0d8a9c9c86f10da203c4709392a6fb0d8c9be9370a7d332ac3588cc8a7af2d2c2b48c88a7a759bc92753b38bca07649d953cf8dae52329ded3bd0fa9478e1a491e2a7934eec9e953bd8f563fd29ddc34506962cea933c41524cd4ee62598422a4cf116493353b3ae7e081c2f252a589664a9421153ab83d65a9a82fc56f20bd1be61a288b126a24d5c37c91b2a7275a3c8d9537f994e15bc5a7537381ca02429b2c3432d514d7e0fc966ca6bb07d4b364fbf9f7e5b0c81350e9a1d2438c370911ea1d31b9436f90e88a1712ec2855355af3a15cc2b58b64a6774cec6a48d150a4a2bba99dd33b1a2e146c56f533b8a2e147c579531d83f207bc5aa450b8a16155a97dc16b26cd4bce7f090eb02a64112153caf50d562be2151c2a7054645b2971cb1715b607d454652e196ba07e45ba450b89760ed4a3e850a9f9b59bc28745978b2a165c7e64ed99db2) (ReplayFast.packedGroup 6 0xcf4b9e4b2b897a17f24c6c58d11ce2fb22ecc11502810d762fd8932866726349f0835d19ae38a466d86ab16ba38cc388937111722cac4a58bd71c425cf4bc785610aea15a46688cd5199e334c1998b710682528483686bb04e2176491b4b71a6e222dc93f93c31c8e2dc2595d6bd1a410d762e193e106ba263471693711186207c5958b7b20ba07bc5754b2ba6e2230c40f834927861b1445d87110d561b1c595875127c92cae4ce901116565b345bc4e2d9a7e2ddc19e85c306924dc49e188c30d8a1b1c40f8d3d2b465b341678bf09a434dc445b927f2786391c36296cd19b1029e0a980a6931b4f8417595f127c20baca6085c327c226341ae871d1a42334c6688e93024e1cc45664d21a6e222dc93f8e331f721b146908d331a5215946248e8b17ea0cec7104d21916e49fc7dc86c51186207c8ac8d211a625b345f6833b26c934861a488b724fe45647dc86c51186207c45c886710aa38ccb5993e505d61d4419d8c4917d62fbc5f984ad0b0617ec3948d210e1e0e6425e8be90d76019435083fb080609bc1389495040623acab24c4985d61eb46244d21aac20bea624d50102f23a5a4c6c35d19ae0d249f0898d189a34bc62485c31f4d31262c68a171a6926369f082eb06ba335c1a48d25131a57c4697498d9a7e1c442b2899d17e2170c9e191610d8a5b3469e435da7c231546288e2d186e1aac1ae9325186e2cf419e93711c4222fc2b08f651cfe15d43bc8333189226345da91ab0d8a1b1c690498d931a54fc36192b7278617641a09240a64b2cf419e8c550d565104625435da7c24c949f0835d189b0bacaf8426782fa0bac011826703d23dfa1aed3e118aa314471686ab189a1c6461b833b176a54fc1ae907caa7f1b1436396cd18a50c6e19c834b2d6616340b6831b11b54eae9a193ab26a138be259857f1c5d54ee29793b89c5f4dac2978e2ea9e316042f554ed881a1a7aa63c57d076952ce0508589037552ae1a5927f26ae4c1c2c5948f2d5149362c6924ca93f478c402858b291f05ac276545f82da15a4aa848919122139298ac76925353b3698a80a11d9931366268e20a88315cc7104b718d8a2dc2a19c80726ce0c64775c16b04ba3baaa13c5fb105e346280fd01f26cd4f9616995a29a43314ca2e8c4896e3333ca2e8cd88c9b19346908b70a7c326f41a985c30d1a4e2e18991faa6cb0b3cad14c4d989615946264e8b9d165c6469f4d218ae615a4690533f8daa1b5c06f49bd937a30dc4de834b19054cde8288ead02b243fa996c7132a7547fe2b7937890cb21942a35117896617f2885c56316e53d9659e856f189d39fe59e856918992dbe5b785750ade345a5b7cb750ada2dba4a6c94d1cfe320a7b1c0cb01b6081a766c5871142139425c899e9c9314fc9df4e459d9a05740ad8e491c8a104c7254ecd9ec6056475b8ed108263b327b1d10b2d6e445a27ac4f5082a104c7b144f5a3fe106c7b2429b853613d4209841b1bd1267e4cf81bca62b161c45084e509d612e425b83af262a01344cf532baa3e17aa992c2eb29814c56a1983aea62707942895303851e517c1494e0f9c1e320c19d8bc89c7b247c9814891827a2242476c1e12655224638695c48fcb38f417d4255845622ac16588910fca095200ac01511d9388e00a8e228987005426152c1802a4b02978c0152955311e00a8c46835b00540d64773802a1dca4f5c01513d5386600a8e18949b005452645fd802a17f2312c0150c49232600a88c8a58b005499f42b5802a0ad2920c0152cc948de00a9798a3630054a634ea5802a3a928d6c015266d44ce00a96b4a2330054b4c459f802a167a872c0152cbd435600a9678826b005409a50d1802a596a859c015271542b600a9650a09b00549895049802a4c9226dc01509b540c600a9118a0570054ac75029802a53b27fdc01525e1280600a8a009fbf00548564203802a080a7c7c01528813e3600a93e081bf005406f4033802a00ca7aac33d03de0da2761c39915bd1dbe19e876e9d2f191ca574e93862659ea4a5c94b16ba0cfc5eb4e8b8d661aac5fa4e7f866a0ce45ae4e7da93e0a52325d1110dee3d5206bc5710732192c37a86f72362035a705d0591c1519362b2864c9cf309743504e738fea204c35588950c1209742f686a09caf1b0cb104e2d98aa19bc62b4e2999b619bc66e4e178e3a4de2707c337066a2f5a701c0fd0945378e92092370a7e42ca2e8c4b502fa52cc2e88695065d174600a857702fa46a4aeb840d0ba2298c99240ab8156377602595129bb75a049c84a2788fe4fb250ec6bb08120c1435185fb2859061ea7f88fb0e1215ec2048305030e156a1a7c01509865ba40194181802a0ebcb7f8181069d2816323870e93f307d45724647802a191a133c7ad04cd2726491948f2355126e12e849a9357247cac948f1a62a16fa133c01511e253ec13384c2933f5a7c0df497d83ae06941034909873a200a475c01502725972181c1051c1d0a6e7618de481ab0db41cd40d38d82557a062c6b12d7d02c6118866704210186093951280bf1af4350405d8b063cd200bc7190aea4de200ac017140a459c00a405b8af253c2028d53f1fbd005600a805b1ff6014412395db1439014600a890901aa017c86a9135255e267c8be4015921203546f192af002a2874123824d2051005606a8de3255e017c02e805b002a))) (q (ReplayFast.packedGroup 6 0x86eae0821a9d3b137c1ce971a8c5318a474f83d51d3918a61ee8628ae9b565c17e42f99cfe0be2ba5c5730aca2e72b43c4871ad950d6a1a86ecac770f9487644a5820e1292aa1d5cd22235b4c17e47b7891e07c4033812b2d0e1edc0b450398e2a226c40983950c0e1bec8884ec9a072550a726ce511d923932b06cd750ad22e42abcd5792c192cb659685750ace2cc2596cb2d0ad22fea5afd63b19c215a45af4b57995215d45ab574996c215a4675527b99c60e6467644a98a46324c254927aad7f30e42ba8b3aad772ee42b58bbc968b2d142b48c6e9c0b3814b5d4a7594ea5afaba3c34b1c8d5cc62b99730ac7715d42b38b62a64b58ec19a9324acab1c2c17782ed0c360e7c1d38032aa175954a8585651b115cf61a1931aae7315c45fe547780d651dc14a57358ada328ab98c56516c55a4e2b48cfa8c4b18947db82ff05f65a4c1d490d0ae5f0cc419589e8ae430e7c86850678d7e419cba9563bac762f7ab8dc31105f15c6619e833b14f55c568689602ae231cacad848918b0e04f4448570f85a64e1a26ac57109a95bee0338e84add7434417b56e983de2e8ab70c98b0606395ab6ec0671d415aae039806b2b2e53cab10c3a121a11db619e876caba7091c8e355cb80ce3a62ac8c48f17f955d63839620aacf0cd419d8bcaaabf2f6419b8c84a9c71ca4259852f2b95192e35a85710722192a7fbcfb70d82185c3858ff69c7738ec7ef50e5867a0cec5974ff7a8d24392702c33d066a2ce253ac33d06762c9216bca3f05ae557c53a4ba396d607e45d142ffab0627ac2a6870b05fd18767db86c12d56574c30e83a92acd2a265448ff71c0a3402188c70d06210cce3958332989338cc62454df8e564f8206bc51901ad52c607a94e2a65f14cca6f52a58e3652c27d6c52f254921fe33a887e9c33038c7d64029805238628d6c0f32359000e0758002a063548481850b3a1664cbaaa1c6ab2a8554862fb95908a9f01ec2a752ef8e225482193c32725dd22f645e86a0a2bb1c9c8ae4a298af628a2528c05914a1358e0888d629d1b0a7c74649698ce625a2439c1cf10e5311e25d8c469c33007470c4a35897628d28cec0f12339047e0e4811e84c7073c13154398d7a5e4a9e8c6b12ae9414e2bd9052a35b116ca1c403782c600da5cfc6bd27a118967db862493d73edc4f545f1a44646b21c6c38d0be2181a544cb67151207e45cf56d3809e50fab65c33b066a2a4ab5bd6b7067a0cd453f56c595020cfc54a56bf96760cfc5d956bb98460ce459d56b795020ce455c4b6596ca0ce464550b3aa9e42cab5acbdb067e2d82b58d6b116be0cfc5ec56b186760cf459656a7ad4e321419c8b5ead4f0cf419a8b4e8caf1ca4385865721a10e261e38388ad4b055413d569da6820ece02783b2ad330e541c98aeead1f1c3c9a084d92d715a2e1a491faacf312cc9b59203026e17f2b32cc7d0ad631b2b31c15520dd195e1e38656acbf3b842fe565d8ad24de2b2dd65b0ae615945a1565b98ca15a45a04c7998d215ac63c5625805e0f1cb12431185da39fc18890d0abeb32bc2b18cb0a37b46f42b595f4acab542c6bc44eb89c613ac25b8e7eab5b56b45ab833d19194386870870eab5b0cd419c8b66aaf31594abc55a58ad231d26aad5ad0aea3552acfd59f2b49594662f8575168d517e19c945eac8f591c5c8856f1af9591e2b585731745591655a834915ad57ce822815d1d3156966a7857517214b760f092dc86b352841958358812b025414a417f82fe56942ad870d2d1956960bf855ca8830c4c06953e59a0215ac6774c7babe631ea714ce2927ca357263dd441171d2f8e59995a516cd2cd65f18b3506762da25f1c33d067e2f8a635cc7b0a3231aab1dc337191558ceb198c5d0ae2319ab19c56d0ad63162b16c02f2c4b12f4b0b56218e1a58b2b0ec2f705fa04e4868561583d2079428855fd91d60bea831d0630ae615c45af5127a24e319c2b78b408b4f1d442d355f38ae615c45c25047a08e230a3f2c2ed0fc957aeaf58c590aea2d02af5c5730ae22cfaaf2cce50aea2d9aaedc0210cb21afcba983a721c935965d385751ac957663619444970f57645c38567173557662ba85691ab14ee6630857516914b062f98729096614bc90193b907424b02aeac3a105da39faae5d36b1d2e0f1c6f855b9ad8a236aad6cb970ace2e12ad2c33f17c135562b48d54ab43568419a833b17a956865f283371921567e2b98571170d564e16595a2a24f15cc89351b78a52147458051718ae2159c6034c0fa2e246dc2b28c0eab230e7cbd0556f847e55baac7d63d0281300635786ad180154fe67486b517c93ebe3aa8fae9abf54fc6af85711af55096a128d7d0ada353aa12c56b284955e62b88d58aae71b0414a555f8bee557aab7c239055e0a3aab4c6590f3151260649448aacf39fc8565565974207bc0fa8b14a78b07849e25561ab821872aafc5f91cfd2cce19d833d166555462b1856b1ae554fe2b5856d1a99490635896ca96532ca49208339067e2f1aa20c5751a954f962b88d788b4312ec2d05365a02200ca023c04709d14c9619d8bd09cff04fc73f5241867a2ca265bc5650ad632da91bc8eb037d3a5e9018e96a0235d342724faf8eb217aa74bc3af27713a4e35a8fae9cff04dc0194e2d85964e1a714c56d0ad6352a42dc6ad10b5348614e82bc96e3) (q (ReplayFast.packedGroup 6 0x5a6c8a7559b849645f2a93cc190ad63032067c0cd0186033c068959b2562256a9a0c633249d417e35f868b0c2d0ece9a083b29f670cf482f4d139f66544a5f3d5271a26549c5f3427f867609fabf6c22b1a19555e72f839f20cd35762b6856b17f127b66b086ad1ab9201619a88048e371c6caab4891862627b4448471b8e364de21d9c3b305f554de38e82e52a6d2f9e1668be6afd736949528cc898c32f0c35a8c60afd309041854b89afd22e742b38b88afd315d42b48d5aa01708ac80555438626550abb3d76704755f9e3588d4e8baf0e642eb57e58d563182b10d4512c423bcabf1c6b904765564b5057e19b3e2eac0fa8d0ca42f2f9490b9378a07319c481c48a98d5e22a2b97c26b2e5d0ae617d86bb0b121c34383870b05de4c4c15c809f0812267a72fc6bf0e16397c86857df8e2a33ba830cbaf0aea35aa7cbcf9720c15f761349748aed3360c28d8d9ead1f0bd4b4754ed8d421a8c300840ea02f0baca89950103561f027d9d43900961f026fdcdfb1f6638fc0aa90169ac336743588d6095e72bccbb44e7f874239fa7c5c1591f153f0e5368fc286f717d435c94512c3a0bdc1bc837b0e0e0ae2891d123010a191ca768032a39347242b285711aad5ede37a900aab4b11fc7a84b5196525ad47758b512b495836593857317995696b0685730aca2e6a775d7b70ae615a46034bd5ab4a2d225e9cbd30d561acc5ea4c6bacd23bac9354bd397a61abc664471b8e361c7463549998916266283cc2e5068641e23dfc1c3022205c43df8260af6f2cbc2b28b30af67322c2b58c86af2315c46585551aaa2362c2b28d7aaa1b54346c685651af92cde59b81f52f65503ebc897b697cb2f9435786b31a152f965f286ab17c14fbe40f93ee9d031ac43a94d07a81e0c6464686b1190925ce4b98e8096db341c5b681f91749406e721815520355f6e35886b317b12db656e8d0716d95f6666e8c5729de2df2bebca8f0ade2c627ccd66d2c02205c36288071f325b3a618c33b059e46ac9c395a30d8e30c25a8c6af059e210c9c38b50afab0d141a48c32afa7162c362956aafa3247c7bf81e5065922a619d88a8828f5a340a38f7e9c375f440b2815b1c355f46721815d20355f3e04e80129ca7394c14d81551ccd5f360ac9054aeb7137cbad57cb9fde5f2682a815322055f1624491bea7af4f242b493e706920d2c9eb4017802e5c82be1c5770a155b0e591899d15b93086bda8c210d5630727ced7c3151d3b0e7ce96c31c192b865708ec315cd5d6ebad84a0af671acc3558c188d1f180c3475791af661aac54f5621875258825a7cb4f03de2af2ba5d4ab19095c86b90834b06923212b90cc27068a30e2b8cc3a72e412cde35586b3166d3ffe7ff84528d1f191c34780852245416e1e28f508987416c2618558aacf3904b8c90ec8abb2b7419a8aca898305f42be84c1081a15727f1c0dd1fc535b625e91449a331ab43558d1890235f146b68da88db3180440897ba8d1f191c34c868f019e1b62aafd5672abd44f63908761227a23726b6c6ab0d6235b2ba4d791051d5cc69e4857324c52e4eba58d770ad22e4ab5ad7312e91142e2ca850aac8330d428e9263ac820d141a48c289a77498c69d50e5a1ca5ad2af9d5f323ed5f1e38987151601341e0f881ef1a0d5f1635686ab1ad15f0e58c81f515b90a9e15386ad0d622c6ab8cc3d321dd138e385870d2baa138a4fcc9f915995bceb3796f2a6270bac86888112625402e389900aad8b5c64b62563bac763902be0c58d15a95efe48f936106595ef686f91050dc643f2989c70b2f764342853c1d3214d17562ea85730aca2a1a964c7070e1a07a4989509f8e3e427a36cc60122464b2436c57bb880e515abdcc7130e2a36025ffd7b90d5e1ab43558bfeaf735ee460d86b51acd5ee635886b318055edebd98aa2af6b1abc3598da8af671abc3598b1aaf63565c17d5169a3d246d41209168af5f0e0428757ad866e506cb334d23ab4e348abd5c393072a2fe2bd4c59b0bc55e9e17781509d2f14bca9d83771d2d5e96203942aaf4750ecaa757a1881a4342ba9c3c71351598eba98ee0a0130bd46ea4edba012598c76d576385f61c2cbb152e589be4b92bcec10f04c55e66954869eaf2718cc7de52df8e524b7c6f855bd85ea445eac1813f222d3efe1bb92d49d9f14fc7674f9d9f7e057c0ac8f9ca88b1aeca22554f8bf62caa152c5fb1f7a194a10bc21705492cae1838b2b00653fce7c195bd12253966adb8f509ca7394c72c8ff29d3b00bc1d844e389c61d6430d49edaa9e3a744f646198c320e942fc85f711d55e1623784a69a77351468f848b1a755db62c3858907555b0eb618e24aed32bac56f848b15c93a4e1158e92abdf455c8cf82431d5d2be6ba9808706f20be232ac49f0c5318a432a4af395f22c5c2448af2aab35c1c31d96cea297452c73642f9a1a20be257cc487091e2be2904d18f02ba40d232ad2090caa3a828a5d18907b24632057c0af0d4144d689192ab015e180496442e385c64f82891c6a10d46021c323506fa2463b6c0ac906ea07b40f4af78e65048e452a81ed17d2ab244d27ebc04f2b1d128602783b080a31284123805089433f5c0aa903c885f10bc250563bac7643cabadc02f003e0502babd43f05f9438609382f521c14e969d28208aeab03ac1005753809e0bf2b8dc4710bc9) (ReplayFast.packedGroup 6 0xb9436295570615285636296cc825f04bc94295808d6f2d142b786b6937f4dc445b87fb24fe1c641a582e5058e5acc18585fb0462365a4b1c719197a2d6c65a858d2816150c0c792068a4f388435585269217242c662418784d6528c50e818692170b1cb6385fb1b4112a625d84a88d6f158c5a1452798ea2d2463e858d0a4e2ada340d371117226fc71086ab178512a641794ff0d8a592a163d3711172201c1aa83190d8a097497541f384d65b3436b835883db0e54340419385d609aca8094c9065600bc0c24017828a064c00b8ce50e562e1419e8a19142a317c9f4937103da22dcad88d5483db0cf47108349067a4dc49be93c31f4e230c0f681f308d6207cad193a90dba0b1c35b879e85e30bc44b1441f814e0c3200bc4a9083e064c0a2872b16d256c400b890b23c21cacad8814503262d5cb2894e318725bbc6b24b69828a1cac0c98c7b2772242e0a281931a261af4ad68c2f12160b0c009828f0aaa5c1c710865912b5107e0a2819309521d3c356841f0e5656c400b8c39185e0d4c6468b6921122052646c4a90326107c0a286ad0e5656c461c9371211222da61ccc7f29c65faa00bc72b002d2da61b082c30026093c12985551cb52d3e4718fb8883f1cac0c9814506264b2c61783532eae5924888804b083e47c2254c14503262d3c5b48a891a0212a466b4b69828a1cac62094e32b623424b638c8c969f064c0a28b4f2b5a344c5f14b4f828a064c38c8cef16ce2b5cb7e86ad1a152ce60f79178955b1aac674419383262ab4b588d132d4d2ab60c981450e562ab459c95b1067a0cd438e87510e9e2ca433b86bd26e222e441d8b4f16b52ce639595b103262ca435e8677155a1c7439788b70ff622e44038b390c1e30e419c82e527760d54b638b691f4e0c2c36285fb0b1608bcbbc948d04ba0c840b584ed25523fc261cc193155a2ca435e86770e3a1cbc45c883b0ea21d3c0a28c91169f3a94a6f4b3f8d8e410259ccfe712992ab653a8d131c09064e33b872b167230e45a78aad0e3a1cbc45c88c3100e207cad883492b4658441b182d303264d9c6554aad8e562cfc9b895b111865c849f78aac969f30e459c86770e564dc471088c3103e5f941a483632b622d3a5ffc53925512d3e33b93711186207c45c88070d5205145ff9057169d30e659c86770e5630e49b88ce7116e418c5af95b12e95339e59c8c390cee05149b88e2111725f6c4038d13190a341c1aa96c704ba1b14bbc8ce6967358342ba95eb0cee2ce438e872f1172230c403881f2c23568c16996110d7a344c82b8b5aac231cac9dcd5b1002d2ce639593712b62230c59c881f270e0b4c9dc55eb8cee1cacaf5871d2c1a15d48318b5f0e5e56c445b94ab1695583635886771c4157ae35886772d7e3882934c25d24d135863558d60ab270e4c6934e93859a3a4a57acaf516020e445734ae1ad322b822e8c5d111cd4106330904092c7180c4b144c38afa130aa65c6b92995527630097ba921312dc484419f8672067a37cc3350df1099e719826690cb15a4432534981e64d221a7d49d069d532e06e94caa273146489c40cf8b1a2fea00cc019019d53261b994c9081d4fa633e8d66a11349fc3a789ed0d5a4fa463f94ab18fe42246c95569af6e4de2a98c6c72a61555e117977aaa870a7cb08549d8106021c2ad54738606088aa1cc6af0d5a2f62a01d71b0bd54f9ea98949d250b1b14b6451238d6a356280fcf630b36178c2399402933f3d8cbd4413b8b0e006c09d899e98c3407c630508986965aca80fc6af0d5a2eda752c4891d493b8608082949d4b1caca6182c3052a0a3c044806b2e0e10aca39895a917b09ac45e4dafa3e647d41ec8e98965b50e402687c0964f15d4214476d8e523a922a6d14f230a09048e34229aab208a226ac68b1fed05160a28fb70bee0dec2a6872b1fee42ccb0197112ab21c1c34584d50eda4a14189966289ab17dc39581451f6e0decb018ff70a9a1a2caab95592e2242ccab4873311722154383838b1f6e422409381391dc24a14b9084d524c52c9604b809d267e448a2fbc5f71de51db6b2089bc8bef1cac0a29649009e1b047db954305ae5f7473f4145ae220514779437b8e1617dc2fc95fc828b0514395831306f50516b88872b002e3bcc1c582d72ad24dc4461881f0eda2c940a2851d186e30947168bb4828b4dc4461881f164a22dc93f88b910aa17d40a28b2727861b144178c3d177638b46154b27828a5cc426684ab1b5e4f9a592cc3b177238b4614476d8e56514400b82d7165217d4779838b2ad24dc445c880710aa1b6472f86bf0eda2c9428e89bd27861b14975882f04ba0c642698c96964b2ca42fa876d26e2230c40f88b724fe22e442a8807028a2c949e186c525d620bc12e8319179e4ea46444b25828a5cc41a58349099a32242558dae8edb4dc4461881f1172201c93193c30d8a4bac12e8319190e564c5e646818a3a051200bd7970d025fbc2b08b2926e2005c45c88b711863e9c403881f0b1635543b695eb20c64ea4596901f2c191db600b8fa70b164dc445b835316520c4c8a7822b165a13b4a3e9045164e52acb5f8a91164a4df40ad876c964f2f2c2ba8b269aab35545ab8c7b29565942bf7cbff16523884340c68129bd5e5e3cc95590cb23bcc1a983132b825a6c00bcb2917624f24b9086b5002d4dfebcb937ead37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19842f7862ca1a74224aff84d09cb7056c0b08165205a3f1c9ba8e5a8e971c9c3a550a781b2518a844c4590826234a24ac3cd092941b601d80692efe03ac869504ba0962a5416982cb1545418e83182d320cf0b345ed5063981a0b2c679505792fa5a5a825c2cd05962b6a820ce1b266d29a6534903ca0730994149500fa01e455c8ea824d1d5d403e8078e8704a24502810c4450bd509fe165827ea01f093c1298e5a828f15dc0a385e320172554b4b4fff81ba4eba646c5b115c906f60df8c8d03793f6eb4180d9255d3b6e76d815702c638926aed59700d601cc6ae951305f6031c07f857d2c713f063b3928c9d3b006c74e4f95870e103a6d2c67f0cda19e46d24ee1ae2e178a752c5812761395e0358e4b9dc201ca702ca97155650545664da3ab763c2a6d0c0c728f1359635f928a9abb01aca798072874b565cae083a49aab3eec7258155204134ee9708d0f83e207bc66a4d07837a075cb824d019a02121c2448c189a0356446014467a312119c8c84047a56201d402347478d061d1a673c2cb261532ae874911d22521b8c873447788ee168a648c29306060a52647c58d25fe3e52646c1d72d05259e38f89668a87150c92c4c7ba87254fa62fc52f0c69310eadc876098731994a9840af8bea02ba618c57b08123b62611cdcb2a452f561d1906697a71abc33386c72a5651d25e3c681059e303a3cdc6c70f352f062c68d2e97675a0489a4b698d7a103444f860e96cb15d4bb74b598b861a348a648578e2649020eac3450b1a07540b69392895f12bc15f838b07f6215a5a8cd050ad633ca5a5c5ed25d52d16292851715a12ca67ff849e94db0014536827d1fb5175e32f87130d562ca2273c7130ae2175a203c40728f50ebea1183af09cd2cee24494f4966f558c8d54b358d5640e2594c48f0d8e54f253acd5d2e723022518c605295a0e64ac94a279a76368cb438d44937f5444ba44681a73e1a02411c82301a92696134860e9317040c22a413b813a04ea4b1c3950726337a485c57119d90ec61d884a12af52246189961c8e3704bc343812f0e56224438d872b0626554c097960305fa04e498946d984d2395a04cc6bb257e1a7ca2b80990029130626086d8913f569434f471b8d7604bc39593148d6f101c019468781421aec2c496e11cae262c52781bb04ca09a4a31811505be556cad5845486030c04ba1468199d6158c676417d8a821c240be460f8afa58a41a74543a2de3f020e7c1cf214e403a0e7c1cb039e412a2a0c409235105f62c48409105e23ec0be817f144d149e5b4911886430b9419044a98e32530a163c6b3201507560b68542825f19dc39595b10d0e17ec39580170d764dc445c88b710ce49fc25481d50ed215043ad95d90ac2149c1638c7b0c1e2d9461c8339191212b409742c7a6e222e443388551c420b1c3558963121515060ea84a90d0e17ec00b860516521adc163979b17a638820ead371116e49fc34385fb0e561814340871b1c0a28c438d8e0524ee1d443a7868109521a1c2fd872b002e18144df85a50d7650ec1a58c89134a269c0ea92632cf254ec1ce831083ab4dc445c886710aa10440f684ad03aa1b143ae854100c91c6e34084a926e222dc93f87190d0e17ec00b872b0c0a227c163871b14632d147dc471b9922322438d8b4a913f1a04254937111721cac34385fb0c0a227c51889bf968a4f0a340c4a926e2230c40f88b90d0e17ec00b86bb28761c4c3028b290db21a041638bd31c422d4418896788d032ca425493711186207c45c8681113e28c498d8bd489531a1c2fd84a9002d1c6e35585691f411a1e39580170d761c6c3438769256e26fc17594a304d60d647f194110d460ac421d94bc937f1c6c00b872b0d0e1da495b85612bb2499438c872f116e49fc45c886710aa149c53a8c7b1c2e1aac48589bf12c529d634380170e361cac3b49265256e158429387190e5e22dc93f88bf111a2cd459d45279c0a149a343c71b0e56005c34382eb030e310a343c7190e5e22dc93f88bf111a29d43439277166a0cf419a915916b12cd693b8b372f3e391c19c8c8e8d0f29d400b85990e560d4c3028687166a2cee38c872f117e223400b8b3718be4f0c59d86ab0d8e5a4c9bc4b3b9a1e5b1c6484b379f8a0d2c59f8c9094eb005c2cc872b06a61c6439788b90c0a1a1c44f938b146338149e48345178d227e3898c3d188a308c59d86ab2ad91c6e39587190e5e22fc446801714621da49d885610d02227c00b872b14621da49d885610d02511483687190c0a485c38d8349166e5df2340ca750d011ade35b868094631cacad88a310e5618143438353166a2ca45188c8d0e321cbc461881f116e49fc45f87790d022f549eb8c311c8e2f0259ac3132d1528c6646872b0e321cbc45c88890c0a1a1c00b8be5176656c4518489f913e2cfc59a4a3185b21cbc45b927f16520d4c9bc93d71462317c8ea8569059a33f2646c599002d31f6188835c98f7381419e83350e020d24b598b5498875cbcae24bb3988622ac5d94b4f98d620bc40786c5169d317e38e872f116e49fc5a58c5f2f3d2f1e6198c2b0d561c64b2e4a31978e28c462fc5fb058d30e69e48b632d662cea5c2cfb92fa6253a1acc26b06b12da613885f096af20849db41d5a6e222fc3bc93c31c9e1b9c92b834d03aa164407a92ac968b1b14bc59778943b) (ReplayFast.packedGroup 6 0xd24bd949a58d7a0a549fc809d1349303e6078b830d0e35ba60fccb72be92f365e6856b17a12e36390875106961d84a1988da97074d548938349171a2e0c3a8964726362ebe40a927f17092e8e392874496972e8c9714407adc2293ca598115080d1b662c482bf1f1a155a203c4070bea536ca2886d90065101e1cf840694e71da4aec4999ad020a3a44ac6ad1331181e0558db28a83370c357899d290a4a421bdc37b2b62333226ac7570eaa025cbc0900086f734445398345112a2d2c5d784d5183e08ac6d390b306f6361c38a8dab133a15c482f8d6a89ab34441a2833509aa205c68e44d596962ebc26a8da71a521c4c6888345066a222440388431b565cdc169931b103620543bc927f0dda1af434385411ad610643034d298d5636aa26acb4b09aa2eba5a5c18d1696418469488171b565154a298da69a5334441a283351a392d2e6888345066a2d2c68ed31b1b552d2ea2a8da70e26063418a88171696361cac18dab0d5655b46cc8cdb896a30c25a5c81728aa369c2b994531b55225644a8baf1a220d1419a8dab2636205c40a8889100e49fca2a8da72e6e1aaca29860920c21aec2a04895912a13546888345066a22546d5931b102a49fc40b88071112369cb9b86ab0c121af42a04895983e34441658e2d102e1fc41a283351b560b6444a86af04ba0a140448b4b2d9e50acbc68f389697344471688170fe236ac44a825d0d5e0b2c40d877911120cd46d397371ec2107430486c5169635aa64fcdc72ee116de14a806b12b5158e2b185b698ab1c4c749493f927e5aca5facc350e3630ba5bdd43b267d2cb68b780728a13142428884bf27ed1b763a792810dba568a575c5532de929b61b784171642571c04749ab8af626aca8348f183e215bc2df462794da3f0a1e0d437078248143139186917b1c9494a476f8d5e51d21ddc3bb1a8a051419946f5ae0e5b3a257c5f529b609aca5783732f4a17c482681f32f190eee1dd8b7b095e336a1ddd30919b60eec5bd84af9a8631521ddc6f51a7234a42b58cdb07762cb419d8c9f1cd62fd21ddc6f51a722bac66d81f90a3615ac3b788bd077634fc389934311e23a2c24084af057e1024699476f877634fc68e86b115d622f43898cdb1f261dbc5bd4f938dea34e45758cdb03f234742b683bb1a7e1ac445e8713222a4d0c5fa8b2d193e39ae57586f51a724c24694851b19b607e445e8c5504ce1c846998e2f8b1a27826a1c6f51a7207d42b783bb1a7e1c4c806905d29de163440a86b11a6649fc5c28d1c8deb336c62a86f516f60cf43b38aeb03de478c2c58e2f0dea2dec19e88bd15d607bc1b18817077634fc6948b710d623a2c7e08d1c8deb1d9cb7286f4965b0cd466d49518b0651c42ca94f70bc11bd62c18767117a0eec69f87131a3a1ac466d86f5193e0cd462a872122ba14cc694857127551bd666d83bb1a7e347435885830ece22f48ae96130a664e0477486592af21bd419d970b17e91bd638993ab0dea4cb245ecc550692336a3a3c7250e8d153636085f511de09ac77988bd060a2cb21ddc3bb2596315466d8c9f06a60cd42a682c305b2513436097091a85153666d8c5506920eec8e382cb17ea1b04b8497670a990c2e390830b2c7e4c1a1ddc7990d065f8c341874318aa350c1188cdb06922bac1dd807301fe3574b078951219d0eee66d8c5506922bac7c986c11cd60eec8cd8e5b22f939ae1618e6b1cde09348974e6b86a6583c17595132fa2415c53443bb87764e6c735933d1cdd39ae0ae816506124c041b343bb851e45dc73582b702ba0eec8194f9399b62fd416c82cb275240f4735881902ba1ffc1844f6f86a646127b0c6b32aa9396eb0794429c97339c68582cd17c1343e1658c14974309ac8a1427da2fe09f4129824b22ed09f674382491cdd05868bb8245228104960b081250625058603581eb1ec20584b8695c123ea47c4acb92f300e60404b3f827c824b04945d08161a3ee0584acb8fe09743565c09295c123e201cc08191f500d60404b3f81eb1ec24bcc13ec4fb03ee47ca092c1251cb6565c5d0807300e2032400e82371a1d049609287431f250496725861f00d607ac7b791571fa2475413e9055024a487cacb84fb2f9504960358f6f2e1a5704912812524313f460f5936d1cb65f2a687c2451a1d392e6ae89509a1f3f440a9903692a325442998f929a071d647254ba19f8e054c816495183d625443a18e5b17425f2c96b936d22ae03248ea8241047a467a5d0cd0f174255940f88d029cb701cc03880c700360542687c667174525466878f9312a1343eacb8d0f20821f7439396df273658140b28e5b1cde09047434d0f8e4a481c5448ba30ce641547c990412a5a254417a92df0fba445c28084ff27a6375431f91011a1e2dd24a8d05112a23fb2828c16102ca37fa7c9c07300e2565c063801b02a23e4c0a9815b1fd93e4e7c9816120a14156914816502c2056c7578fef26ea41525d1cba303e246aa903c7250d061d148f0c7552e1146aeb748d04a353437c12490cea26b1d5416c939b02360a4a728c15b02ba3942898c4fd11b13bb63a185109dcf02640be48fbaa021c2c1b945418dfa49a4776417f8e2a3b9a04cc57d0d7610242a088fb02fe1c249538098a25319fcbb0511d8e2a44c288cd779222317ecbc5441d8e261ad444487f1108655c420e8284a1d3)) (q (ReplayFast.packedGroup 6 0x463422e804301c214043c0878910e2214cb3a4501a19a00d403180430b79104e5a8918d08ba010c2098851109e1e1441e878d0a0245d407d810502023cfc8668e6d006a16f6917912b0cad14065a8918d053e140479f841501cd140616180f7147246545a8918d00da4a3c8c3441380862d448c680e1092610542098f3f230e03ec8ba829f0a010c8e5a8918d232211741918f3f01ee03ec07c917509ea39b48668b51231a010c07085bd02ca195e482864389f6463a2dec05310a221343c2811f000201a227ac04316a24634a589087232a464c31c916e86472d448c6919108ba010c0708079064640d402a81d309e90c8e06580c901860c8c86680ff2782573a280d087232a01b48c94323a322072403c8b51231a117402180e1064613d63ca8877109a14e42498411082a13d2191c1eb00862d444fb84fb0bc5010e5a8918d0196010c8c783ed07c20f541f58e6d230e46248c9810101ee03fc1bb806d22ea3cfc86691950dc616d414f864323220c8c0e488d90b7a140402a90348c872d448c68043231e0fb4736810122ea0f548c483eb23260f848c3806d232a0a7c22f80ff219a16d407b8f3f00f21b8c07080c70a0a40d402a815b038a1dd45e69413082a125e7e7835b9422462a191cb51231a010c8c783e1230e0fb4736804907aa46241bb80c3209a03fc86685b50bc60d6c4b9918480872d448c680cb171a010c8c983ef07c639b48c3810101ee03fc1bb84f322ea3cfc86683cb09f613bc8c886e50b62072481a80550b7a0a7414f8299230a46548b686430646125a2decb51231a117403c80e10eea21dc20884150a7213d6954918a892f0a74993918480872e345a8918d0196010c0368639230e16f47c1810101ee462c27a91751e7e039c3c58821251d010e5c68b51231a038406580c3232a2ebc8c88497230e4a8c1bb861f2f2613ec81a805503a6010c5e3917501f6041479f90cd120a16c45e68fcf009e195a5e6c199266652221adc0c70192030c826835a978f46448ca80c70192030c5e38f3f009a41341ad875d23092f1e5a8918d232a1b8c14f919108be038403c95af10f21b4a021cb51231a117c070810101ee03fc8ba8f3f219a0a7c03c934b0085125e5d7919116a2463422f80e107ca39b408080f701fe45d479f90cd0dc6106c07385b1092d2ebe2798b8d96a246348a59189079a2e0eae09186842b1a6c8b682152259010e02480e7082210548c5837900860eb426f8fce96a3042408195d081cf039c8964043808644b2508c18d0322420c08a8a10950b37cc53ac27912d31a6c8b6490badae22ee34d918a8edb13dc482476189e64642340ce6d245e241427d83c1231116f6736918d22960f9495191868ad74334736890502be1f747e7444f830a1c5a1a7d6a12811080657f81f5150905fe42687d101da16d410082d30b7905f61a786bb089e05fc13a8b830ea215ac0be868106921c843b0950b2a1a2f1c2d3836124e6554440b86c50bf61fc4b0586a08ec3113c5c1834f02fe09d42b5817d0e421a041a48e330d761d442fa93ad2a1a1da45e385a724e6554436286831dae0f6cb678f3b074e1db22b5c34f089e15ac3b0844f02fe1d443408c1f2a160d0c39082cb1157553424dc49b24e51d8622783530ec21a0460f83430d0205fc13a87bf859608ac16c91408ec3113c1a7856b8ad6102435d875106962e34362956b0d46162c12e9307270a0c622b5c44f069e05fcbd98baf08f913061a1931118d5113e1a7817f04ea2e0c8de817d0ad61d84b3282cf05b2113c63c822b06a60d148a0444f97061584987834f02fe09d48de86bf275a4c542608ccd0f3110968d088aa869f58cc2128d510e320d3c0bf82cb0ea2568c40c88bb2a965092212c17f069e0b2c6b78751084a08ac7149633284a113c1b0881b0ef21e6432c86830ede1b1c6af442582fe0d3c1658d6f04ea2e0c3a69633089e09fc12e842505b21b661a991408b4f1c8c1a486c724e515ae614856b18590c0e05084090d8620bc351870904ca5bfc36c801282ff242c6b78539069e05fc6a889690b4e2e0c0c687512c661c7439788b9116e201c3fd826706060d0ca9b926b2cd25b043df977c921705fc4b486c3262a2e0a2d3cb830b4e354436193148b4f2e0c2d3834f080e4f943378b508b4f2e0c2d38d6f080e1c6ca8545a78cb22e0c2d386771fee38a22d3cb83080e1c6c5c1817d18f2169c5c28cc11216236a0bfc17f12d35a24b5d95270ea22e0c6078a7502fa2f341a1931b102e242e4038c6a82ff05fc6074761987615ac61f417f97061a1c0bf444f97060d041a1802306050d3eb42890b19c505fea128b8302fe38a43609633069e3b5c6af8667046208444778cb6869f05fc714856117064944227834f06fa35b2227c17f1c5215845c1925127fa127c227834f869e0eb2227c70b06ee1b0430b873f0e7a51dc314434f8d8202747798293052a013ca39430386065e4465343038ad65cd20bfd42517061d44b19872104ce32dc181858b2c5e5a143a6875119c605fc6764303ac662e0ca128267196e25a46af87210ce61584a97874d0ec2237c3bc9629134a113c181828704d248dc00f834e8ec31584a978b830ec21b1435e85fb134a5314bbc869f06060a1c20692369a235c1c2069545199b1cfcb0e49698e422e0c36389691c8e0d040118cb78696) (q (ReplayFast.packedGroup 6 0x31c0f585b103925e9c81a859310ea21ec3d587d9291207f47e795971209039e20d95c9143502ee01c8b51231a02ec8c380fb01ce39b4bbf87810f0e1e2441387a710421f5c429926f231213cc282918f206a05347fa918521065e0c0e881211f9e03dc86689550a72154c268918a81ef16d45379089031a25e48c540e781f602ec8c3803900862d448c680e1018e040407b80ff01ce45d479f90cd231201e420d84f30a0a463c81a85b500aa07145e68e8d1f9e46540b8878f0f221eac3eb8ff51dc6420c0c6947882e300e43838b51231a286ca36818d032209e4841916d064e0d9207dc0fb01fe4334073918909e614148c7815b2069039e05d918701ee039c79f40fb807203ec05d918716a246347368171231249bc414878d0196031c06489051fbe3cfc20d849482e313cc282920881772d448c680bb017a117c22d8459232a46248c5806d09e614148c7903502e207fc736920902fd07fe8c283770072010c0618049209a26f20bfc0cb0192030c0bf90cd205228e20bfce6d16a246342da817f0f021e1c3d387d702923fd4537810b20d2420a0bfce6d008648bc2de8f3e82e32d448c680bb08be24bc8ca40bb817600e406380c905d60d420a6c0391fea0c9484140fb823a516205dc0c30196032405d90cd2052104a05dd1850176570473640bb838e03ec79f80790072010c5a8918d01c2014c01a811f231e16d40b280bb22561e043c387a70f2a1f5c151834722be29bc0a69083031a40d4194947c81f7010c5a8918d01c203dc07d80f91cda45d4866835f038e047c8c780bb000205fa08fc4f30eea462205dc5b502ca4ed4895403980862d448c680e10176047c8c781711cda07fc79f80fb01f245d486685b502ca118401c8385225646143c3835f038e5c7a230c45f08b611648ca9189231613f4281959c870b07fc79f8385230e013408f918f02e239b407c90cd02ca2d448c685b501f645d405d804301c200e48958a790f121b8c3728853232a464c249942d08221dac318403982e239b401c912c82ff059402981c7233a05fa1c2c11f231e05c473681ff1e7e03e4866816516a246342da80fb22ea010c340906d0f0e1e243eb885309ea02f4baa835f2c1e46121adc459231507fe05d80c3019603240ff90cd205205c4ae741ff82e239b401a811f231e02ec0218b51231a16d489581650f061e1c3c4878d0fae214c8af908303fe461c1ad8411082a1fb21adc04316a2463407080c70b72023c2498fcf08b20d6a0ffc1711cda047c8c78035008644ac3c488530f061e345a8918d0b6a02ec063841b143642242dc849682e3047c8c780bb00862d448c680e1018e03dc07f8f3f219a16d40ff9187083605c40c6819903223f3c8418a1113d2462c29c845916ae13420b8c0f71e7e2d448c681ff230e106c0b89189023e463c07f90cd0b6a02ec02180e114361e443c987d710a6124c05e922702b6141481a41ff82e2462408091750176010c5a8918d01960ddc8988657232505c607b8f3f00f203fc866810122ea047c8c780bb16a2463407080c30cd2461c0248461082210548c58379070a5c9c5758539210606440e181ff02e2042c0888a050a0e40d20ffc45b00b216d43e193390f72214c06087d11c3a0b240ff446196a2463422d80ff219a047c8c780bb008646b4428884f268a20f43c68461000e0ef2230c0f71e7e03fc86685b91f9e0384063808f08c206340c88539116b27a4841466981fe433407b8f3f16a2463420d90d72359047e05d811f23120c8c79f88bb116a461c073cb51231a04048ba804301ce465437183ba81cf01645a8918d08b6106c07391850086038448586690b4a234424940e781fe4334080917500f246743c580e692172d448c6841b08b6016402185391216420c2a993bf2315242e0208b51231a106c07f90cd020245d48b2829d125e461245ad5c11175125606180cb019240a48ba8b51231a038445a82cd092a2346428934524dd22ee06180cb0176032408f91891176433481495ce917739b45a88775231921c684187edae52462a230c0e1018e16e40478461092d1dd627b800320691a0607b8e6d2312010c070803b00d21e045a8918d104e49ba32bc6e5077516f607d8a38823f13cc05dc11f0175140627788d4823f46445a8918d0b620a6205dd191017646241918f3f023e0a668668215820a104a08fc50100f201645a8918d08ba010c07081c90532047c9a39395109a16f49a784931cda1054080918b042a45d214cc50116a2463422e80430cae39b40809175053245b43408851268a242a340c04316a246340708493082a22ea32bc1c916a2463422e804301c2032c2de885110ea124c20884150836462c8c392cd2b6d16f603181eb0086031c3c2856b245d14065a8918d08ba010c070850123160dc420a8de08a034654280917502020414866805900862d448c685bd0d9a234442886d100864d143f645bd9cda00d486681c900f22d448c6845d0086038408f93470f0221349a2922f2256124c0af918f08223f3c340804f09be546a280c07900b22d448c6804305860a7c3719349219a104e07f95ce864703ec07b95ce817746441918413231602ec79f80fb0a0102ee8c883230826462c05d8e6d0202140628091748177104c8c5850122ea041405d4501853e0a644b491948177104c8c580bb16a2) (ReplayFast.packedGroup 6 0x6d20e0c00f2efe1e1c430852a82ff00e41f083ed230e39b402792b0808f03548c78027231a00e40bf83e107da461c73684d909c2011a0bfc0d5231e009c8c6818f231214148c885ad02fd06d68668ff512aa420a0ccd083032b0694700418f81aa463c013918d0072063c2da85ad219a46440ee820e831f03548c78027231a0f540bfc00f15c905c60ee820881f749bc020841b10450356013918d01aa104407d40d5804e463426f9187029a1314007803915ca4b5c736803b2efe1e043c187a7104a03541cd9189002213cc27d91910b1e4d6481a414d80720f9407fd2d71cd903ee26f91870072106c79f813d119903b601c92d6804f009c24f40d39cda02ee1ee80a5a79a48ba021d22f00d23cfc076946b22e9009e20884c50072368c8668027231e010c991842d1cda462c052978523110296007803907ba0dc442f92b32321010e2598802804f131401c89c109be39b48c380272f0a55da013c0eb0076003c03487810f061e9c41280d50736462400884fb029240d2007c00f219a02ec7368027231e058c7e794012411009e00790cd004e46342ed820b001e4334013918d0bb6010c79f80bb1cda00d40718039031a129c24f845708de11b420891892316023c1b8878b10420ffa042d3532199010e00790cd008606c47e7806b1cda055481a8163231e009c922918c8087009c8c6800f219a00e40358e6d008608242ed918f2412058c21e8fce808701ac7368053004e46348e09187001e43340e081d703ba076c0ec90832322461481a807b02aa3f3ca3588cf22ea104421980ed053a462c1b784630f2e2c82013c0390086003c8668085040e009c035800f219a076481a80271cda48240aa85dd1f9e233c9469328810b003c866820b0087009c00790cd007206c47e780851cda055481a81d9041e009c00790cd03623f3c0428e6d02c6463c0da85dd0eb6010c8c3804d08920a2cae74043804e003c86681a7210606c47e780851cda058c8c785cb232217742d28043231614fc8694043801e433401381b50eb6021473680ef03623f3c0d39083021e0634021918908b6016434a916d2b9e1974a259184810b01ac0134043804e01ac0138481001e43347368043010a3f3c46781b126521b0c21e9209014a10ec3ad85dd04150296994804b0362233c9fa84dd287d02160428e6c8087009c00790cd0072010c7e7808582aa058c321903480870ddc0d89329040e036c0ec920909be010c25084ef11b2034a013c085230e009c81a80a5019a036c0b88e6d241205547e7804f09be03ec1bb84a125aa0f2c27785f3119103ee79f800f219a02940eb908303ba46448c481710902452c0a6918b03b6461407d80cd01ee03a407f918521061a6c3f3916c82e302145c1414d882a3922052c027206a003c86680a5231e48240ab8e6d26a63f3a07fc75d23290296042918701f6009c81a80551e7e03a400790cd0072570473681551f9e512c8c282072d0625f40c681b30b961774841875b2322044422e82630cba462c34a916c804f003c86681d9007205443ee801b1f9e009c27d918f02c64ac473640279e7e003c86681d90fba3f3c01e891f2106065407d8151004e03dc00d80e9090200e48c48059014a462c89092b12295029600790cd03b21f747e7803d123e420c0ca8151021600bc00d802d01fe46140e6865d22da0ab482480a481ff07640a880271fc6280207dc039010a461c03a95ce810b3cfc20d838b0902003c86680bb01f603fca25808481ff003c86680f71cda106c07f827528da1e4c42988d30b4a3f6a07fc00f219a512c8c280f71cda014c0748079007203fc0c68a1b0f160b6c14b879503a2073481a891f210503fe00790cd2896461407b8e6d00a6106c0748079007203fc427884d107a0b6c14b8795057a07440e69191251e40d484187a3231503fe46985a5274902168c28083010a021c911908322da113418b89b081f702ecae740f788be11748ca91332321032e01c92b0801f003c73680bb807201ca007c00f05ed029603c82730d3609d48ca808d05564d2a007c00f1e7e018c0f58165231e1db48c881c902be3f3c48280eb0ad64d8448f84fb019a0364841918908ce06440339083232202948c3804f21a20dac1bc83bd231620a429f883d080102968c2803500f2014c01c943710524d143c69347011a0a7413a82db22e9010e385870709be3f5a007c70b0e0e018c0f58165231e1db48c881c902be3f3c482811301d6014c01c804b0ad607940ef908309f6003c052958f05d628fc26f8f572aee4f82007c467231201ec8c2804b010200e40c6800f044a00cc1b58043077a4d149a3829d055645d48ca8287289d010e8a5957708825c5a007d18900f645b4151865d22e61e74008800f268a1fac12f83bd04ea452c9ce9576807300e41918f3e807302ec8c88215219a2d448c685b108ba010c07080cb0926213c3c68039011e00fc896403981ee3f3c10a90cd0072031c0c681911169032e5a8918d0836032c8c340f796a2463405d9191042a43342d8845d0086038401e819901ce461c06595c9011d032e01c8b51231a032c20884152b6e462a01cc53901ee03ec84180391e7e064414c4039817600e4386853901f6157c84180f7018603e4866818f1f9e012cbd040fb807203dc0c68da081ef0a645a8918d0176464422e803901c2)))) (q (q (ReplayFast.packedGroup 6 0x3cc0fe87d50f0a00a40c74063882210e41ad84928053018c1bb80411e7e06c486681ab2106070c01385a5001e06348c680f303fa1f5c025808103b60fbc1f69193231e137c2e48eff2d7205fca59802900650106013818d0b4a01048c380bd1cda066486681e52106020c047918d036a03048a541b581c6003c91781b50f0e46443eb84ce811f07948418199219a02f47368041230e009c047918f09be458c21f83ab0c262962047c08301c606342d2800f0072023ca75918907ba48bc3c187870f1a1f5c0fe96d5038e46448c28471035a3e3c8b68e1922e9023e01a80e3082210fc04792a70f2246443eb96d483cb066404480270b063f2a0edc5830bd65654279914a833302f40209187009e063401381a52106066400781cb03b6173c8c88ff50f521eecb9685390a7e4a848c541db8222072c007941f231a39b401a80e3001e1e2c3c094a9011e48bc8c5841107da0de4170918e817b01040e09186810b4c8c8c640418082038c07280851cd901060138039017a463c0f2903525ae01041c5818d0b4a003c01c8e6d130e46342ed90cd03b63b8a0f2c0bd231e01041c58027031a1694007803909ee46444498e6d130e46342ed90cd039207f40edc7d50fa61e143c6922f011e55dc20894ea817b00e40f29035017a07ec0e8d083004e169400783e7245e1e1c3eb915f2802433205ec1e5206a0e2c0c680270b4a003c01c81a5219a07448c483cf03b6106c20b918d2316224c7368b53245e46443c08787254e209c3eb81fd0d2202f41e041db8082003c01c81db03f7224c73641d1834a43340f290350082063401385a5001e07ec208808f0f221f5c0fe81c903a107ee0d290cd0082063401385a5001e07ec047878b0f2220843eb81fd017a07248c895a9271e462a0fdc41b03fe46320f2c027008206340fd882d0f22079450d808f2312463420881ff88de00e425141fb831a009c2d2800f25a21f5c7fa8ee32106069486641e586da0f3c02085a5001e5b64b6d83bd2dae46348c880bd08d2462c2e79195219a379c13a925f14ea45d20edd22f01c6516a0e8c50523210736965946e8023209c3d383bd00224d62003c00707fd06d6079800f006a48bc3c187870f1a1f5c04794a922be10444384199a80240d20cac8510f0a063eb99912c829b03b473640d5a5a649ba021c0390822106c4668f3e804f003c01c80d5230e009c96b8e6d029a4334021918d2efe1e0441387a724de462427d90351fea0662021c18f029a433406a918700724b5c736803b2f0a46240218781104e50dc95a84668087003c021418f80724b5c0c7414d80724b5c0c7800f029a27e4541414d80724b5c73680d5230e003c0c68195231a05344c38f3e829b05340c68039009606ac841807b03860eec95880f3001e00e4736805300765dfc0fd87810f0e1f5c0fe84850f2a0a5c16482df22e9065601c89c11cda03ac0da9083032a07343c088212566127c2539525232211bc8c5918908225ab20e6c0d5230e2704736803b001e063c034419581aa461c4e08e6d007606340078194836b03548c389c11cda00ec0c6800f0356065679f8195011e1e3c3c2818f245d065601c8411082e521ca2492c52315063e06a918700720534abb9785231905c634685c32325009e8c780271a5605c4395918f01aa461c0078039256646341f080ed1cda5dfc3c08787104e1e9c430926f0a5a46242da8505219a40d40ee8ff5041a069484141718e5600e442587550eae03fc8c8918f01aa461c007803900760f9c08f90cd02e216b48c68b2927a6012c0d893fa82e3003c8c780d5230e0f9c572411f8b5e218c89540d5ab2e0354007849f15e6463206ac171031e03548c48027001e39b408f918d088210b421f8f3f231602941ef91930a6e013c39e9014823f05c406a9189001e0f640ca90cd023e32348c84195801e03548c48a7125a203bc1ec845b031e013c0138195028220c40d88789245e3cfa0b8c0d52312003c01c918f038239b41ee81cd082206d496881d1231a116c0ed80ef219a06549a2883110a21e24249922f0b5a3cfc8c881b102e1065620880d52312013c013800f00725b5c1de918b000e54740348f3f0f0606543c69083011e3fd40c681dfa57240d20edc45b07ba46b442893450f0a0ef4003912a83a3003c220842d1e7e02ec8c541cd81aa46241ee8027001e00e4b5c8379231602ecb6b8f3f105a233c80981ab0fae43340c690832daa070c8c892272cae46320e0c04f0195063e06a80270232044c0c7918f0a1e1c9c69541b58f0e003c1ee8a71245e46342208f3e831f009c74e853700721c9c96b963d0c22296206ac02701aa011a0bfc113206a072c08c811706ee003c30888d911aa58f422b846f08f6462c8c6919109f214fc7fa918f0f6216b4b924047aa82013c02340d5804e013c1bb83ad269a162470f80c186ee5872014c79101d6014c03d8411007244b40148dd9049a01b479f9175232a1104a8e82db08ca0a5c060404786ee5baa013c00f004e463406a918f02fe2b940c79189036a0ddc26c8027231a03b473680d5231e011c81a817f001e00e42da85ad219a464423d81dd2cde4b540e090831fea4b443c3922f1e7e06c410441c1809e020c0d2811509b60d920dac0ed1cda009c8c680d5231e011c81a817f098a003c8c38dbb2efe1e043d381c10b6a) (q (ReplayFast.packedGroup 6 0xf9c02180632199003e0089035000e461c01a918f0052009c2d2800f0f0e2184a9d853d1cda0f9c2968029004e243c2fb8170802300448c48039005e045c08c80ed007646340208a58807703b47368039022a420c0039187001e24f4bbf4039800e461c01a918f007200ec1f380fe807700ec8418069029a43340039187006a463c01480270b4a003c01c80430f0e1f5c8af8f3f0102012c466814112120c4417b40698076420c00780391fea4b443c380ff00c7001c8c38029004e003c01c977f245e463479f85df01464a34466403b839a018c8c88035231e001c8c38029004e16940078039219a4b5c736803b0086047c3c388610a56131496581891452005a031c02925960d92021c03b225500460138011000e54ea008c02900223cfc02581df006a050c02180390052004479f80a30d860edc0039187004e003c28885950b3a0aa4953908301aa4632008c035076e00a401385a5001e00448c68063206a14442ca859d0b9e27a486680692105018e0218027000e02242c080630d76114a021c043231600e401488cd1e7e001c8c38035231e0f3c00780a501fd010e01c8029119a3cfc008918d076e009c2d2800f00c640d402184670b9e43340349775210501a69de915e80c700d48c78007230e0f3c014800f0a7a39b49178781104e5b6c8c887a303a1010e0148035231e001c8c383cf004e1694007943700ea20b2008c035231e001c8c383cf0052009c2d2845b008603a486b8492800f00d401480270b4a003c01c804f000e111c27085810aee3cfc0349189010a018c8c592a10a9651948c691910bc6119c8ca80e912aa4ae484181cf206a29ac0888011287a21343648498810b01a48c48035231e0f541ee80bd231901a601380070b0213841bb96b880c700e407f80290072001c2238f3f006a463c00780ba800f00d48c78029001e001c8c48063231a470479f80692316034c031808480d3018c8c68007231200d48c793231cda0f74031918d264639b41bc842d0052470479f800f245e1e1c4308069098a5ae2034c035231e009c2d2800f0a55018e0039189006a463c014800f00720f5403188510f0a01a48c5808f1e7e48bc07f408f88722332031c007231200d48c783d508b600a401385a5001e03b473680ef00c6124c79f8411245e1e1c03ac861002e14b2034c035231e0f5472a4047a00e178a003c007038239b2003c0350052009c003918d121e011c26c81ff2eba05c2003c0071e7e01d41bb804f006a00a40138069082210548c5808708ea435495492a3008e505c960850a80d3003c01a918f07da48bc3c488530f0e1f5c0718029004e1694249845d08be11648c89195231625e40438a85210645d48af80f72199001e01a918f0052003c01c88cd238210e4208918d231611640e08e6d01de0fb40318851109e1e1441e800700d101d600780390216044c08a90352106072c0478f3f26b21ec4429807500c700a48e0918d0072233401a918f004e169407783ed00c5023e1bb8113206a045484181cb0232045c0858035231e009c2d2800f26b21eac96887d50f0e457c86693531cda48bc1f683f1231a464c020c46f11b100d6014808f006a461c26f8046806b032c01c802725ae39b40608f3f006a038c03c8053011e16940078041231a176c2e3846f219a46440e480eb2316118c1b7841702fe420c04181912eaa065441f8793031e1e7a0cad18b00520ff429c89e903c246141af93a722e90646071803502fe420c04184170392014c01c87d30fa21e34a82818fa6e60a5c16280df214e45d20bfc19114d903ae0138041231a171c8c8808f019600e496b8e6d001e0dfc075919508d605fc1f491930a020bac13d8f6e82ff009c2e391910bb643340e480cb00724b5c73680c11e7e00d4071807900a6003c0348a97159a1e04165879522ea0a5c16d40eb898e497c51c4041811e00e496b8e6d008211743b040cb819646340478039004e00a496b8e6d09e614bc8c8845d00825b4c8c340cb8072009c047846f0c7a458a060c039004e00a405188cd0d8603048b1918c8183009c2978027007200a4466858101464b5c73680c1230e010422e91910b924ada060c029008e023e01c802725ae39b42d2800f2312023c8c6914b08b603bc020918709be0304208819509250306020918701de00a401385a5001e00e480996b91e7e0de4917918b0f121054ae1408f811e461c01491c11e7e137c02780270b8e46442ed90cd0ba6003c97285d9028210b484197512316064429f8a86811f009c2ed90cd0b8e00e496b8e6d01d6119c8c4800f07a600ec0348781104e50da020c029004e169400780432efe4e8c4694029804e1694007818d00823cfc02581b10356433484181c30052461c047918d01e607f43ea87852efe032c736408f8052461c0208f3f036243340d590830386009c0c685a5001e00e44e08e6d007603ac0fe87d50f0a01a41f39577231e11bc251844522c500a60208f3f036243340d590830386012c0c68027007200a422094eb011e02f69918e6c811f46242d2800f01d607f43ea8785225a5ccc12683dd22ea463c48b91628053010479f81b1219a06ac84181c3031a009c2d2800f231a03cc0fe87d50f0a00a4acb8e6d2296063a014c039005201d603a8e6c8053010479f81b1219a06ac84181c3004e1694007818d231a) (ReplayFast.packedGroup 6 0x2aac1a18e0506a6162c64f85610a760ed457141b595562b3418081db159a09d402186c506020bac19d82d30e4a17ec15d847d0c9e205c40d868303c206d420e8e730d762b7a180c6590ce61e640f041db83b62ba2170c6bd2bae1c94bbc8d1129190b6e2548cf485ab149428f806285931d9c29a84b320fe108c2bf92ed0e925a3c308915c858b147481742238eaa324411142bd8ece25ca0a6c1d702990ae635f965480871c8402140fb879a03ea155c63b069d0a8e35e9038842b0cec10a406f8daa01ba14cc6bd164908a62fc82288523544c15c42798a3a192a139c4bd2f5d098e3908f9884bf14943db4225866a527a10ec6ad2819085635794be84233f64bb4420f8bf61a3a106c4bb0ece14cc2bb932f12a2165a104c1e103ff1aac1dd41fbaaba1d5c8a941e199ae314419983491a8207ec69a81e1201a4c1c5bb88e12612220c692908b15cd07860f082eb066635041dd8c510692458469e872503f634d45e081fd897628b20fdc3331a8231441a483bb03f62ddc0fe8d251f3e15cc81286a9011e34620fecc51069207841dd89fd05d64584b3c8d3c83f70ccc6a0930903c20bac7cf8d2518a20d2439081e10776458469e81f317e2267402185650ae21b14a138d2e83c3326c19a8345077631449f0872105ca07ec0fe81e11a6a4c240be8f9f0ee21d4cbb8934311ae4d443ff880f05aa0b240fc86cb061a49c4b5441e199364f8462881fb03c107f662881fb16ee07f469a81e183c2584a0fec335068a40347d981f51782527c7cf41fb87761aa468c81fd16ee07ec69e85fb169e34bc18d808f1a6907f61dd8d191d160cd4b858d3505a658bc2608bc083f70d140f2d161077507861dd81e117e20b3c16c9387102a49fc40b8807066a0d1418a8c5106a65aa49678c9f02d614ecb4a8d2e83c30eec34681e10ac215fc7cf811e83c31af4a5a41df8d5a1de442388132e820e4c2f693e682db05b44d68dbc83b71c8c3638349166d074633680672ac239ea0e7cd6113d9073619a8753101e1be48d98dbd0b22087478041cb848e001a0e3c5db1b45070e9d4833b118e205a0e0c2d3077506d6573822b152d06667ff971c832b01ac03995c1131505fe0bf80ba83131a0c998417f828a322c6638cc5031205fc66141919fca1d0c801418f9d0a1d0c74a40bb998202ec0c4818e8177326456180671916330433c8cc70a521ccc45c88c101761ed40c8838b0726329c1808127027a4c740b44191998e326433c8ac30a521ccc45f883700ce0fe466287690912511465340bb958614a4660806302fa562c05d8cc4831306446608c2d1916331435582d30ce6062436286e92c36228a0c4c1950d7a17ec0c88cc10e4a322c4dc86a10d3e5c1c7fe864f06fe25cc1a98c9903120cf45aa93092c3a018c3a18ac31aba019c28f8eac832b4c940c88189198106463418cc526622f4416c8c8b059630b41a4835323aa19fc64c4189985a331464582d30312331c38e90472a9506260c88189158625cc1a9974d2b9632620c8cc8b185a331416986ab0e2601d20c7ccc50ce630b466182310bde25cc4b341899586322c9848b5504164c7419e818f031233020c7c5310c6a32646538cc50cfe0b4c4434189a612331464582d30ce62d5419e8c2d22f2206c3bc86ab0dda120437486c50e2625cc1a994ef2f7a440c2b0937f05b21cfc95b417f92e645820b8c6c70cc6495a073c0e901cd05360d38e3a81df03bc5e2411f85a624da08cc683174504463a99523103e12041b481eb2841042e8fb91f307ba3a6207fcafb2e262a3a07bd5d31d3103be1158c8081db24249b240eb8bf639e2071d33f2d990356298874a802306ec53180fd0021034ea768fe32415032e118800681830d1498d40bd8682528c61740bb8d561abc05d940f1816148438c954b1186207c5f286dd177d02ee35686ab0e9e02ec38c954b1186207c67282d326364e1c1a094a3195102ee34380bb017a0304a6c88c3103e032c38c86ab01aa2e5c67c81ef01a50356395975f0e61034e355874f22f233e2065c6ab29b2230c40f8ad70d561b7455a40c18d561d3c29087192a962b5c46182d3103e4e1c1b096bd158902f6355874f16022e3c38c954b1186207c59c8cee8177499439585990ed1028e04e8290811f1604a5a40858d8a49ca034d767000d018e6be8c6719da01a40318c09011e35e436097090109023e6768c67069205f46768c6705a61aac389977319620bac047939b0ce60bec051936d2f7e2bfc7ed933d014b3abcbe6910281474e6c03482eb05ee0bec3a1936d2f7e2bfc7ed933d2081023e0318c0902fa33b463382d30d561c4cbb982dd196102166bd86672cee0d24108406980d235e46bf871b1a921ac46338ced069204bc0318c0902fa19dc70b93c3066a1b146248cb080d305146bf406399da319c0348cb1068605f40428d790e26018c8eb40858596319c0348cb106860cec39088aa80d3018c16580691afe1c44633833b00eb05f48ee40699afa0b3c3578c67067605f403491dd18ce1c4c6bc86830b4e35ea034c17d067609d416c82cf0a8208ac3cc8d7880c71abc6be404386760b2c01dc34924e500e638c9292806b389c73b4029a4c6146c13d4027a352440a008c4450c7a547a007d12b26b629ba003c2fd000e009c007953b002240d40039187006a463c014853d1cda))) (q (ReplayFast.packedGroup 6 0x4bc68f4049a8e2127a01ec46726d60764189820b08c23ed40268f2f01c243bc02490f106e200f413a849f21e603a420a80910f1e4d144fd974d1b590126233936b03b211841058313009a03848778f2f098a0424024802f2da236c487680fb21e50126233936b03b20424230820b0626013407090ef1e5e12cc262804909d243b407d90f3085e521ca2481031742559c9f04049a82e4354adb92a10092037406d8ba11b5a4f82084c31300b6505c57c40e188ce4dac105827509f613cc070808725523e0c1ae966300b5038680c90f703a63ed40868f2f00f243c4231814f283a0384084960f02064374875910f053a3e6a0a7d0f1203243dc0e98fb5021a0154797803d08ea43cc0749267082a0a5c048878f0f5659cc0a7834d09064bca0ecd36b009a119c259950911425b440f481d9030a124c288848508e1124ea8496d108ce2284259804d26d607a40ec8150890b3f8c96c846f002e121438b8c34890b3e948808ba483b3036ca4395b708e2247c23081d9062611d67d18fb521e643dc79790772f3a43c2238c5111f7e14320f4d36b009a119c23881e703ba078c0f483131f4611847da90f51e5e41dc875901902ae4eec3de4471a6d6228425984e52a12152c3ac85a326c611ec238924f0d3d11c6a8496d128b101362338555009a233c46689c7018e0c4c3ee84712a761184b1d92cb27c111c626f91eb0c6e0ddc07ec62903690136189936b08ce1554105804d08c203f4b3d93e081fb58ecab380fd28390136105855501025b44a0b91c1009a404c7728033018e583c1be837702a2443c0da8daf06e609ea233c13d08cd11a67cb8d5488cf161caae936b08cb1da479a4461889204bc544445dabb249448ae445b8062115e35e860304d2115a22cc0870d6d115e35093f10d49114e09b820e88932db47ce4165a0de39440b242c78bde198416344478e52589221fcdf9048a37da147d7070f4a0a3a21dc0c9272d05967128165204d1096292848f11e109de28d82768847047421296d1282e108a08ec4b32c2e04742874439923e17a428843af869602c208ec11d075d108e2119660875f12fc017801b075e5422219c4bb24f9109625995090a1e16cc28644238036007c20bd65902a10ebe3878611075d104e0f8923487ff0b5469b851b1a4d0ff625d8f1d2dea14421fcd3f7023a0c1a1e5c5fb0c725e62089c113257a58f21e0c65b0cbe0eea1decad705a62c6a028c05124c23a42028ce6100a10e6e5d482d316cd0d6e5408a7d151a0d6c5454385a29245ec122916886df0eec166947e86db1a0cbb2436b8ce653a21b4c33d27c63d521b2c4b31be10d6e169944c86a30d441ad90cb049e43621adc2450482439a1a8d0c521860924864434f8e265f7a100c20115a10c96ae095972a1102be2fa8999015d0c8e3ac91ae862f1c9c17a8dd509664b7c344430d845619e440b881911121f84b35957084b70b2c03381f904b61ddc9c442e182f2527432386bb0be24b74350414d829a069c7b14111869e5adc55c8325022205fc18b8ac905c2237c3bc830d0d0e2af2170c34f2d6e0c94191811102fe0c4448183510d8a2a9c13d82e12d662b021a8cab91f722a9a1a7cac915720d3c56287130d560b4c1ad91dd154d0c9655c834f158a2a4c3598713064a044418896cb05962a9c1a891dc86b70c94088831106a314c40be434f864604440bf834f157a15b4564848b0d5a2b241888683062e4cc416c904b15725b2c611434f86460c4434189030be654848188e5f060d0c96088817f062e0c9453f856f1572082cb5b81f506a22b241699179102e206c1a38779069e2b121a8c27b06a6440a1a7c11102fe0c5c1888683036a2b1c24786c70dd50d1e38993d4864b0d1c1928a93157250545534347864a2a4c088831706224c2455c8abf02fa2b2438a88a90eba2672192c11102fe0c942c4857d0b0e2af45608abf237606d2192c11102fe0c5c18881b52d562ae456482d31e6a0c9455f851706522b147fb86832fc61cfc8a84329891e1aacac69588864b42cc09e8ecc82230c443b3811115725adc02e96ca86472b1c55c827b22c22b22088c1b502222b141928abd06461af4564904b152608ac0ed4323957a0e4c3588323062e0c444228a7f0aea226c99688470ef217b49f38ac8864b1aec047831082232ae40da832306221d9c18b8ac905a60c9455f8327157a160435f832924a22a4c357853302210ca61888573108a29fa193c5712c4d0c9655c8ac905a606d41918311062e14d485984b314fe5d7455e86ad16c90c8e18883170e261c545628abf0a6a12cc13d83532eba374c6e6873905910c5e564867f03690c461888ac5028a2b2a188cacb0e362b2c18893711172222455e8317152657e40da4317957a0c5c565831126e222dc93f89030d7a2a9c55c831304f60d4c7dc961d2c9a1b143008abf0d3e0e641bc91f0862f2b2c00b96b7159629fc1888719062e4de48ff856902fe166456043178d562b22188c66f15910c36169821c860310949d441db8d5619c41c98b3a836b0eec0da8aed159a19f416993711186207c9c395b1157506d60da8a971556076c55d82eb294a0d0456681f322c22ba20edcacd05a60cd4b9e944d2a9a2054574825d24fe441cbbc41b5959a0b4c13a86af06760b640da8abb15565cf41a18817100e5aa40b58abb159a) (q (ReplayFast.packedGroup 6 0x38c22d820f1765013603b803701da10dca928755034e03ec018802f0c0210341bf92830316042434d804d00d655bc34487ae809b3afc39f873d00d60132084d39b2e0103ee03b8037086e1d5404e80a101f65c04084860f1ffe103a084c0970142115ca62817708162dec95540fb834e06bc04e8269050e1a74019928702421c3c39a87250e6e08fcba240ed813a02845cf8ef30f3209a41bc873d026a0eb2022cdbd135d00de0d78f34800b5c2c42286bb0009003e17682fa800b14cc00788450d52063403d807d260a03ec0768005008a045c0848695212e42441f38e2a800b2114007930501da160c0c68079037e00142218036822f160c3b381a72842500c70140ed81da0eaa01bc0ad001201fc03c81170d2a3dc47bc80371bd1045e056800900f201f46ef8f4d006e3d22084c0ad001201ec03f810882171aec4224109a16e38d47d48037215d003e007813d108a03b435d83aa81db184cb09400f827a211435485832d56003c07681ab01f6042c16c8108821701e4085410d920e0b2c47b410b8d72412c8318e4b00ce0e546f2410980fe01e403e8f590d2a3d1207dc07900fa272c4b289f313de0cec16588f5223903b6422807b00f201f4076800f0b0604e43b3853301f5003e2c196ab108a1d9c29996e30b0616940c6807f00f2042c08481a50bd610c47bc800f1ee20f9c6f4410b8b0606c4810410980f601e47908f191bae3c4c1f3836e81f7233c99540ed9e221a542a7400f800202d403f80791ef23ccc0078de8819f25743909652811b269ca0a8982807f0854af089228073061c51086b10a9a2992012c72b0072009401f812e8073023435880390e36033c5ef8bbd17de1c7433a872f117e1de460c8d0129a5033e0468039004a03b45da887f0e32033a076c6050e3a033c43f8332819f162c0978605019e2634a6f40cf8ada1ac42c386750726148c243872f1172230441d88830856324c04481eb29c9023601c812f004a1c6c0468be9176e2ff4b7b871d0e5e22e445b88070ff603b407d858b11ce033a07dc0390e3602345db96f70e3a1cbc45b927f129e2f62076c5230e3a5bdc5ec8bcb2abe23e4b609669068641e41308deb1ac61fa206bc709097212d425b845b299204ec019408d825e0094395803f8b0e1192012c71b02fa042401280632b4e035c62e8d17221a19d428e803f117222dc461874f111221543fd881f099a1bec37f95a3011a182a06bc71b004a018cad3817d0c0a1ac4199803f8cea0b12012c02501ae18141998025072a44e437d86750a321ccc45c88890c160424461881f02fa40bc3a788b70ff612b437f871b025e00e4076803f2b46023612092e6807f03ec62d402582121c6c0978039004a345462c803f254a03f201fc5230e36316493c88c3103e22fc3bc867517f235346a786ab091e040c3738a151945009601f8675004900fe3028332804b1ac40be812f031a00e4291887f0726121c3998025117222fc4608889107620dc441838d077e108421583f31926118c072803f011a52441e1410982fa1c6c01c872b274204240858cdf17b630ec66886bd0e3a19d497e88bf03be33ca085c71b01ae333c33a8963155a40ba084c72b274205f438d8ce324f6018cbac8cd482070cd4b9e40fd97f2405c65140d78cee035a07dd4d91186207c1339721184e1dfc9c3858b05862692076d6f7176e2fe49b883490a3222e43bf88070b1616345fd857d097653ec1da955f25f62f2a074c2eb057500e601c80df8e5604bc04fc3132c9900e6359809f0e36037c19d833704560b34074927b007103a609780e9190a337c17588692be23382074c66f0e56122c06b82da81bf19bc0be86b31c41027e0be86b304ea19dc115871b2ad20cec93a8d0501ae33a2048c5890d76112c22a809f08b1020602791eb03021024829404d8c6e03f2023c4670a5e54ec9b59203008e1b0431a83a10bea0124bca8117060e5f0c80f8e588093514436097dd0065011e02480870a5e00f44848c7d2a7600f4024842d010e14bc48484670b32480c9b58f830d0a5cdc023859d13d24bc4a9a831317ea47ea024c03d0d86480c9b580490102026c026859b0b3a037c22993ce809b00f4a9d84410a5e119c9b584b30bc610f47b18470809300f4361857f08a24a9c2bf803d0d861144901953b0a5e12cc7d687a10d86083ca9686a504d203b201ec03d08ce12cc02493532802013426f80e123fa14447d8850f03ba246c383809128e225543428f7f05c5024602484670415013602484672a76082a024c313007a013423380490122137cb6891eb09c203848fe837d01d2040c085810901f64f82084d4710211042e7f1960f2c2a128c7fd933d1e1104260849717089d0426023859d089d03ee1a98c3501f5040e097837303c20d4c61780fba3e6042c8fb83d5138247d2074c46708c1024602484672a761182024c03d009a119c6df804923fa54ec07481e116de024409786b12fb103a68fe953b1e5e119c13a849f01d243ca024c04d1e5e00f4233827521e201248798415012203a607490ef07aa07dc87a975b21d903a687980e900f20384876963b28da0f843c590f525ae13ec27981312c1e406487b90dd21d6015469040e186ee47aa024c04921de3a5c24f40498092127c01e84670a5e54ec87a96d12e2e06144e08e4107ba27fc9f0409183c2) (ReplayFast.packedGroup 6 0x6ac0d395250eb600246ed8037034e06ac47f804d005e00fa026c5ad1f76438c0868157123e3e2201fd11b26321b8c09a800d02ee535c87f40378d2a1a746ed88ff0b5e16c401793191bda04340af806b1da100be39e874100d628e200ac69d0d2a000c34d800b001200bc0d781a72a4a1d6c6ed80150b6216bc92d8741241d005600a8135001a05dca6b9104805f002c393800300121a7434d8079003e3e142d88f3703ae3a0c2589498803f002c001846d0d3a1a6c253849f27a603244178fd2802b447c65585ad0e7a4492005c0150d360054001807b00f21a5434e800b1e46430401b95252176376c85186e3005d002e00a800311fe002c00f82ad21f1007e00f952500f601e47878f2504923c4a00fc07b00f2007ca928f0d007e3c842d78036807f01ec03c87431e29007e2368f0a8017005434e8695000601ec03c801f1e3e42fc01b802f1bb6428437090bd007e41ec07c81b12c86002c7d5873d2a6642c485c84c915320b3c4e9403f80f616bc85c8743214900de0018008803f005434e80030012007c017d4c70269007e2d8848b005e007c4e8858d006720bc4eb402f92d620bc2c68970803f01e403e803e802b005403e807b213a48b4001952505b2425484686e312fe0b2c4f2401580f601f484c922d000611e434b80152a4a42543aa922d00ee01ec03e80091bb616c42d6908d20ea425c07c873d056a426c84786e500190056916800300f601f4348964320ea00242d895252129002603d807900fa276c0bf89751b7a202c3fa821514a5000e0198015005e153c03c807f00fa3d2c00f80031ece4c9c0d6400380fe00bc03c8015000601347be4003812a00cc004801f002a00bc2a7818b000601fc03c8f7b278a3d9c3939309012e144c25f92832d3e521c7998f770b6200da04bc07f00f2153c0c58f0700fa3d2c79e80ad017201fc03c861f0c92577c7a04095806600bc00a85890d8639f4228404d80060132019c009003e0054017800300f201fc03e8f4b01ba153c06d928302464a5c9b48f6700661a648a2403380fe01e404a402f8006007c004802f01ba036c23c83570166100c06b402f8006007c00480150066025c91680b5016e55fc9cd802e816f035c916402fa50600bc08a92af149e103a05ac2b32705025e00a922d003e025c9c69382812f005400180968167000c00a807b00f23c8c0598f2680671a6c3438003003e002406b8003003e005403d80791e463c9c3ae83531e2d000e004801500f601e401980c703c607740f3854f296606dc0dd8f0d1e064aa478d92d7085e375c0018f1e8067002400f801508ee1c9c2a79283252e1544016870f0b4601e403f80dd08fe11ec2fd8033033502ce3ae8f16814f35b41e28702812f01e403e8f531e9e1d747a340959efa01363ae8f7a8067520c11c8f40803f00543e0400984ce1a1c004400d803e2792004d3090afa005403d807900fa0034019800903763c44b518f17003e04ec2a7807b00f2122c20584a51e3d007e1a289c2801301fc00f801500f205dc03e8f4b29ae3d9c0048f3328de025c04a403382fa01ec03e8a1302fe018c52986ad066a36f438a941a801300341af81eb02f60054004801f886e0252004c4bb0afa06fc03f80790aae3d649b680091bd100364f2804d13b5002603f80791e6601dc03e8f4b04d21af400488eb003e18041c48b68801300340048001017201dc03f8079009e083c019889f06ee187c7ba83c3105a20c4968878902923c1c27b8f7907ba44aa04bc55300ee01e403f807d002a3d2c132859f0afa135479a40958d7a005403b80952072311a04ad64f081a15f400a86bd02f601dc14982690066025c0de8094812f593c206807702f604e4019403780f601fc03e89db147605fc0318f431b7900560508275015a02cc05a80b700f601fc03e8037012e005405389db142628ec0bf86ad0ace36f40e6880d0de2529a053c07b00fe01e403e81091082045a00ac0152a05025e03d807f14a6279452089cf0b1a21b4470894f134100de00a80370afa025c05389e500f601f413389c31b7a2034441930901da0ed2053c0a100f601f4133804d014e053c84a90ab050e0adcb1b89a4829f123c24589ee814f0284053848b02770d144d740a780f601fc03e90b5212a0a24143869b2bae428485f86e1214a1cfc85e4097aa4a4faa026c07b00fa27444d3899510824d5ca4b8988806f005404e80a11426294c356826713b601ec03e817f066a36f41a2880f11c658ac0cd80370986162c9678996806f1af403d807d04d209b46dc908f2c6e1d4c276817c802b00dc3aa804d014e05dc0bd8097013a083c34f86a504d2005430740ed9466162c8458924814f01340d381ab014209d40c6807b00fe01e403e80ed0316029c0848841026a045e8d389d1135e045c507413580f601fc03e89e51386290408bd2f71b79042603d807d26ae04244eb8dbd1369042697a80fb80f601fc4e740a7815a000405980b5016e01ec03f89db1426294c51d817f0d5a159c0e687151b8236dc0538db481db013401b8755013a05e4071c20f06e5035e0c592a90e4e44242898f9501b612c2026c037086e1d540d5809d014201dc03d807d01da038c02689db1426073c525817f0e260cd46de880f0ea605f42b380d714765d3ca0b860e81c7025c04e80a104ce05d40bc826b05ba))))) (q (q (q (ReplayFast.packedGroup 6 0x44a2807b00fe52544a1804d8afe1172005c00112621af40018949127200bc002880d11c201347dc826b0d8a023c06940099fc653b2001c02f0002000c49c8945001624c2001c02f00060ce419e89a713ae528c1a080091311000e2b7802f00f601fc03c800313ae273c43787cf034207c44834003805e01ec03f949b03ea1f143e692f5103a273c0018362805f00140008077005e016c49c856f13ca02cc2bd81870812269c19c8727097628d49f594ff1862109c090858b005a006c4e9870f2a9e1c542fa819b13ba1b1c38f86ab105502ce02d89e5005e000449c89d1132a1ab4420884726ae02cc68989a6816715bc03d807d06720c7c379889a813301fc03c86b10732447404bc847164d016e017807b00fa016c19e856f29361f143e793571b7a025c04c8a1f015a270c2a68a60815b1c4c7404099812e01ec03e802f00b6526c3e293571b7a061c4e1409780f601f4017805b29361f149ab8dbd24fe1f2c42387cf0ade0cf403f8079234e025404b8187170a260a04bc9af0a9a286204ac7131c21016e017800100fe01e402d81871282255c8d3884124fe0baca518341000a391c0cd872703f9016e0178001126a013440388172cda07e4479402f8d7a0014017809513b500be35e8005000200bc0c3854d012a284c52586b112920cf42ba871300f601fc03c889b0ea6211c3e7842903460e2c1cc812700b6018a017c6bd000a00bc04a817e805f00bc03d807d1b7a201c40b970e812b1d9c4ef402f8d7a001401789df14a5023603d807d138636f44f2404d800201ec03e89351b7a24e201fc00513a23f044ed403980fe01e42ba94cc805f1d9c52940058002256401780050ade15d452b8599144100164f38a770002256419e807b00f201f401c8981042a1fdc3e68004807300bc53b89e70002256419e808d009a00e44e2803f100e205c060408d80ee1c4c38a8a65146e187431282ff2c4208a473f404d93ce00044ac833d29f2279c0008959067a01ec03c8004805f00044ac89e700f601e45228569067a001453b89e700f601fc03c807d0f961f143fa92f5042a52544c08a3701f6011c52b4005834207bc494400180020134522802f0fde4bd403f807b292a28dc50b8004809b00bc3fa881b0fde4d5c00089e7009a260419d800500f601f46de89c514ee0b3c35780991442447451b90230ba100be000804d1302279c03c807d005d0136046826700020254510808d00fe01e4522804d0ace21ac42388ef14ca1ac4214839314110256b11808d8002279c03f8079138a00fc406886d009a29141a2808d1442028420483031ece4f142a7408d8002279c002803f26ae0cd40238a370e2a15c4a308a76809b0014000807b00fe52540238a36807f279c01bc07b00fa36f2002c001000a268a006c33b00f201f4006402f842a29da002c00113ce295c03e834900122914002898105965054aa6858b124e2712002c00113ce0d240048a4500f6099c4e2880503f224a2000c0050001005616785a6801b1abc472400b8692002603d807f139e4dbcb59400386922642000c0012a260004001817902ea0bac004807700fe01e403e813905521c9c502800b1e9609c4526400b82720bac0bc8647070e23ac29382711fc60b847c8400380020bac00180770e2e0cc47bf960f04e2002c099813911d6191c6b6400b91da087c3ac87571bba56ca004cc4d00030024001807f00f201f41a980150002257c4c1834923863d9c4e182cf239e0ab49c840018006002400a835300f601fc03c807d1b7a0d14405880f2152470c7b38dcf0fea238c0d581a71fd243ec00092cf001a002a000c07b00fa36f4406886d00fe162c0008997139e593c4c840018b1601ec03e8dbd101e238c406886d10161fd440487ff068a063403f87211f721b140008975139e593c4b8400185ca0cd4056800100f201f410a802f02fa16ac262841e805f1d4c35486b3044e532c530401580f601fc4b089a713b6262419b834b26ce2034407886d11c6273c98389d70b16593a004c00300f600242c5801512c2269c4c4833726ce4e1496740158012162c001807b00f201f4005808d1b7a594c40587210fea003610a89a0801701ec03e80cf12bd0026001800900fa003400a800b00f23d3c0d390db005e269c0fc8900805f01f400a800d005e0d4c4c4834b238900be0018015001601e403e800d1e9e069c86d8037068a00ba01bc97512c207e447b4015800601ec03e801512ea25844af8dbd100e205c9af88f6802b01e403e801502fe269c2c689b5138608543fb8849132a10244d740158006002400a858d00f601f419b831d1016211c01789d713ca10244ca89d0805f01ec03e8337063a201c40b8e2c802b005400fc349273100564c483451305003600580030d3623fc34e8015001a007cb0c819b1f06188a00fc695035e1d6c34e8ddb0e7e01ac47f95ce801b000c34d8015003e002c7ea80791eda3e1c7c0800d0dc60b647ae40158006002c00a93d309621a7434d802f105e4a5c8a2402f89621a74a2487272931005601780150d2a000c00582d9000600247ea8079006e00fc2d8804d0962025437186df1e5a3d7c0d48efa812b01e400687271e623a0cb95404d80f205dc0eb81350dc63cb201fc079006e16b47ad8f6b0dc6003201bc0790eba3da2017c0150d3a1a54001800b035e) (ReplayFast.packedGroup 6 0xde57d86ad005d00ce00b80470009005e00295b102222b741a28017013e00ca00bcb0716322b74ad88111002e2a3c0ea8b110e2a0d147d9800516461da4356926515f5005e38a8017000a1af456e95b102222c8c98a811f0d5a2bea019c04706a60c4c105844921d500160198b070e2a2b7455295b102220d14b61800500662c1c00b85650b322c42019c00515ba56c40888aa51c5a205c1a2809f151e00cc58e871304561acc180956d04fe0dec588825d0bf60c12019c2d7000b2b74ad88111154a38b440f881705960d142ae8afb0d6a001458e802f160e027c54780ff0aea5b9c0e186ef093500be38a942e800b2bec56e95b102222a9471688170c0a0dd40028571160d007e19d82c6800b2c7404f8a8f000a2a9200bd7d70017027c0be400985d6529413593f9202e1f0415882df0136344a002cafb18aa2c8a001c05700a60962000c001000a000c45c8017001619ac0cd85fb0012236c40b8fb908fa1b14a57897e802f2684005c001000622e4a6e4009800622e4000800926e2002c03d807d000a000438c8def0006205c9c386e11341002e03e800500021c6400188b90ffa5b04aa6824926e1002600188b900024dc400486b90015002600188b900024dc4004800b8cee26ea004c6592a31000e002800100f601f44038003001236f4046973b13050026000800905d6000c0f9802e8013000439581452b62007a001c0032e220002001c0030f8e0024000872b2b065924002800100f601e4093813d002e24d466d833d0016068a00fc807003e1fc40028079001255f44af401f800a01ec03e80388013201c01940038002000c004801e806700dc00240098002000c004871b1419000e0048033000601fc03d8867292a201c002800100fa00fc00b8a0f04ce011201fc07f00f6219ca4a8001007e1c6c51e403f830e1a1c01f870d14520bea01fc4090af65bfc76c905302420bea019c0030fe2001403c8033007e55f44b6403f80661fc400280792afa01fc03d8867292a201c002807d12d625c46de895f1dce25fc49686ab16e100ce3f8800500f201f44bb821514c1002600080050e2200240198571007e05144bb833b144500fe03f807b10ce00cca4a8411100e0014000807b00fa051400b8a3d04ce00e66de89ba8067000400fc1451455002620888b724fe20ec40387f1000a000403c807d0d62007c097898f24d63ee44d986c5001225b419d828280131af4135920b04ce0022017c66b0335007e03f80790d625452006c26b015d00164f2800100f601f44c4871d2a9622e4403800512c205144ee812f202e269c00f8320800b00044c4871d13ca552c45c88070e5601ecb3395b1134d000e0a28001805e27940008127005e00fc4e98907001a001402687f71092220c00189dd1396109401c89db13a214d41d19516800700bc006804d0ff222bc3f9888500062584357833f0ce608ac04a86091ec231542b485ed0d8a00cc4e84001805e00fc4e9800d0006258419f8005000201dc03d807900b6276c29a89e5009a1fdc3e681a30ad215d44eb89d11b7612d4450975d1212020202dc02f001a000c4b0833f00f601e42b781a30f961fd44f2804d805e00340018961067e01e403e86af059a0a0201fc02f139600bc006800312c20cfc03d8079120e04ac2b981a30f8a1f24000800500fe4bd4a4a89d7265e276c3d98412805f00bc001800d067a001403d807911ee07bc4ae905d102e1f1ca4d81a1033a25d42b48573024e25c47b9896c805f003419e807b00f201f4165803f005e0a043a681a10f9a20749c4403f801a07bc47e82cb00f201f449283490d5e070a017c7f510364e22006c0011272000c496807900fa0b2c4988349001a1d340e1400d800224e4001892d005e250c38a800d12ad00be0008957000200bc4a48939000624b4165833b00f201f410a87f51036451c479402f800224e4001892d0596001403c807d0ece15fc49883492972070a005c9350ad226d2001c003005e001403d807f001600fc4ed8a3b0ad2016c031804d0f921f143ff92f50a8a151c474858b0dee1bfc39385310a1a265c0a194b6809b000c01f802f001628ec2b489db067a01ec03c804d0341016e51d89db067a01ec03f8079095a2194026c1ef123100fe0178005000201ec03f803f0bea016c4eb89e5009a525443688e11f8206240c9898903365d1c4d3405b800a00fc005807b00fe01e403e833d00b615a404b8099068a36f40b6880d100e12ac3e688170346049c83f931b1465026600287671e6a15fc2a689b2812f001402d8569067a17d43b3802f000201ec03f80790e2a5254256886f25ea219440781ef1aca02cca3081930119016e19e80050d7a1d9c017800100f601f4520805b144a1c542b9875b0b02283ca3093571b7a344c4da405b9242001201fc00b005e00fc51e802f13ae0cf435e80050ece3cd4047857f141e0264512403f800a1d9c005800300f601fc03c803f00b60cf404b8f350afe28ac256886503de247204bc33d0ad201ec03c8099015a1f3c0d08f3503de15fc488405b80f601fc03c89dd009a1ac4a4a8399012e21aa01fc03f0ad201ec03c833d00b621bc3e781a103de02ce35e8005011e243202dc07b00fe525435e80050ece3cd4047857f141901360028767009a274a005c0010006252402d886d0015016e0028767005e)) (q (ReplayFast.packedGroup 6 0x5f4629834900fe1c9c3908d3700a207e41ff89e10b16163469895d713562de444a8d1a808b0eec022805300fa02c461b407d808a0794029c341294626f2022c07d0c3e014403f80a7021e0eec09c833b059e1c7c363803b17a6014c38a8045114649fc3af858b1eae312a09cc3bb014e45841a48bb4821f01f40f080a7003e2ed41a480b10775029e38f8bd7139a187c03f83bb0d8e0dbc16c8c370cce014c11883af0162229c4518c8306821f84445927f05d6528438b82590c5e3b1415d8069076e162c17890732306544c39c87431e7a029c475843880fb043c03e83bb01620d041a489bd294209ac5eb41359a5a15bc88541178ade2d3203ec07d021f1584028807f0eb61d9c0be93091ec901f638f805100fe08c403e81e107761b1c0298667114e228c3ff888b24fe539c3178ec50bda1bf41db858b0c2e0c3caac81431dda001a03ec5c1077501461dd807f0eaa1ae402886892586078433985312c261af435d82d906de0eac24f91df23d228c4691848b0b822fa2028c10f05d601fc392811700a21c2431992cb0e865f442874051822e01fc392810f05d61c3c15d87590d7a1aec16c836f25961d0caee81b52fa20ff409a871700a21a4ca504051897638cc17586a71fe209bc13883c9165601f4063927d2d5604e4028407d9c4601f209ad60f212601f6039807c822f01fc392810f05d60aec3aa82a50e89043e35e86a900fe383c35c81e10e26045c2d283bb05b20dbc339813b026a2f249c38345023e205c1a98bb50e0a201cb1784050d964d9c7ee81970a76043c43941358d7207841b782d9026904ee35c81e106de0b645eb8135845626f436c41179c1e0b641b786bb093e0eec35489bd06a6371c8e88117253a04ce667848b19a9045e03f8b6f261205f203fc07f0666051403fc3bb19ba315c1698721069202c41bd813316fa0cf401d931b0d8a205c2fd880700fe5b3c12e926b194252bc08b8bf680ff315c1dd8cdd069202c41bd82d302662df419e85fb0e4200ec362868d0b864f84a57831300fd04ce66e813306760cd45fb9017194104ce62b83bb19ba0d24058837b0e420b4c01d86c50bf604cc9f082eb05765dea099c3bb19ba315c1a4931b102e201c39082d300761b14058837b0d725b3c12e926b19420bac13894692f4504863878df1082e5bca077c27505b22f9c5ac80ef2fda09d416c868d0b860d248ea95b106a5045e40a927f02423ee4362915906f6206c3bc82cf0d5e1ae4bbb825d24d656c408b8ca1225232b2090c81b0ef20b3c3578c570cfe44a49368c63061a320408bcef3073e0e9ca289714822b56ec9ef410d91be1de4aa440ff8cfe4c32069c5312de1033e6798cd101a633c40678cf501fe33bc2f7810d0ece1b1c9e88cdf0b024adc2e08bda821b043407f8cef01a633c461d8cf301621704931901717b504366688cf300c6123c0be80ff19de1aac0698cf10cca427c2eb834124c6528c87240ff9876034c678872319a233cc33280ff19be1ab42448c39213e1e6c45692630b16220c08680630b1a33ac4938b61084a2b42086c0d319e230ec11880ff19be034c6788cd119e630e4453888b0ffe30ec39186ad09121e6c2c586c7019e33d4332862b0c5e1bf41db85331e0a0c3a07fccf301a633c436380ff17b633443328c3b059a1dbc11888a70fc209640338ad081ff27542578cf301a633c461d83af190d033e07f872b028a033a07fc0d319e233cc9e38bda81a7334461d8cf301fe33d433d871d021a33bc355871b19be1224a61906719e6043467786ab19a203fc67a867b18761c7438d8cdf0912530c161812f0e5e22dc93f88bf01a61af42c581df134a4832086c0ff028a33d2084c22f2c3103fe6688cf301fe018c24780f919de19c4355810917b6418c1159607114e1f84acc8ad0821303e467780ff00c630ec3908cd119e6123c33886ab021a042424f83ab12c648f45a29200821b03e467780ff00c630ec3908cd119e6123c33886ab19d6163497486c52d9a498c5a285628213061ca2e926313e103fe3b380f901fe1af4b8581090dae277c5b08cf319de1aac1a78c3b19d6517c64382eb06b1042607c8cef01fe5c2c5b08cf30d560d3c61d96cd190e0834a2f8cea81ff03e4677876719e633445ed90630456076c7528cde81f71a0cb0940f98d061e62076c5f30dea193a06bc3132395033e6778cf5019e33c42fd8cf30cde30ec38e872f116e1fec0979017190e498c50e835481a7393c98b86c52d9a498a067ccf30cde30ec38e872f117e223459f4035806e00d2000c0012a8502fe00080be8183000443b40b980024cd205bc001118902d600095ae8167000410940af80021e7a04dc0012729026664a817e812f3bac9d496b4811b1aac38982d306d102060da820b1a76281a03fc2d906de472a03ed043145d01ee389871518d101e68f0874680ef01dc0f881ef19ed01de56981f51611016e6878cfc80a7199c3b7404d859a0b4c5ee40458bea3e0c82d8ff2807f063c7484039846254a40e840178d5e07d4bc78016806f00dc1238253237100deacd91ec806707e40314017902e248a002d5b102222b742ae8345002e00cc5838b232636207c0028b110b3200da002d5b102222b741a2855d16464c6c40b885522c20dec2fd8033160e1c5400286bd1256159408f83470d5a2c7457d82b909a5) (q (ReplayFast.packedGroup 6 0x29c08980be816b02d45cc833d19f502d605a8b6316860d248b08b9a816b02fc19e80b5187a528c1a080b119f902fe3808c8906722d8a053c0a7016b0cfc19e8bdc814f2cc419d8b62810b04ac6c14057816a04bc02b80a72bca342c0428d0b19ca1c74b0f40b5814e04bc02b95e519ca56b438e961f1a15029e097805716ce342c05395ad010b2f8c17580bd03e6021468440a78d761c7405380cf0ae6342c395867d1f422f9405e93c3010a1b1468491112eed029e68586bb0e56161401b867b0d1a2b5c18981950e59015e02b872b0b85015e0538349025e1c7439793c31f4e22dc46186c50ff6207c02b8361166656b419e96cd174d015e1cd829f08d60d2419e905d039203c402b931b0da5015e44e8879015e02d402b8308814f04240978349010a187c38e872b2e6e297c5d4872f27863e9c118833d116e1b3c10287fb039207bc05f963106121eac0534109825e0d24042861f0e3a1cacb9b8ba90e5e0cf482340a785d22922042c66320e10206b83977680ff0f8401b405384ca5a049c14051866a21f2022c005006e5d340338c3506a63a6201bc08100fe00dc99780510e4e14cc490864d2c2606d40478085129a014c05380450bf60f2caba870e808b02040228cd91a4e32745bc8c530256135a053c08506a6029c03f80370a66014404787670eb6584c0da87090e1a12f4bd8810f07fa50c4084410f80fe12fc01b853309fe4fdc7708150821341042e28510810b01fc39380370a660204028808f2c260bac04297d10e1212f41fe869f098e144421c892f0e2d029e03f8727006e14cc0408051011e584c1a089bd0e2e0bac04297d108721c2425e83fd2861021603f8727006e14ccb0982eb0e1e5f44286934104e63f32029c07f006e020499780451a62334c5b9805303de078404c83ba810300dc028884500fd014e01b80fb00fd00de040807f00a61c9466a803716ba02140f080a702120eec355810f05d606d4be892cb0e864d04499870f019e12ac13b410f810a07840408cd5006e2d742b7810900a6029c1dd86ab0e2630dc390807f0e4a06d41058d3b05d60aecbe8867313c60d0446b86c52dd9042602980a7006e044c4a540a78102029c04281e104562f5c61b803716ba3354641831b19a612ec1a989bd00fe014c3928051036a082c72b8d3b1c86090c12690cf02e6437a053c353137a00dc0da820b1a76431a042c05100fe5c2402940378102043c0be80cf010230dc66a8037137a0d4c042807f00a606240f08081186e1c844e68cd500a20eec3558673014e334cb5988db10ce3af41fd948d0d8a3cac24082bf0265029e03f818903c20eec33985fb0e4a0144aeb84bb0b421c3c17682ef0532029cb0e91fb078e1cf4aba40a785ea088a042cc830e2a1c845eb8e0f07761abc9a897ad249a162c0b594c719a500de0408cd500fe014c02881b50a36021404082eb057601fc1dd8cd50d5619cc626901719a60dbc16c858d286a04cc2c496e52d564b2c01f87410e7e00da04cd179103e0252040c09902122dd419e80a70e420d24040805300a20eec169931b0076205c362880716e217ecbbb806304ba0c640bf82eb126504261dd8099014e042404081170692475c5f7811f202e05fa08bc10f02f90426389871503c242cc0314099814e0d24040805300fe06d40fc809902420424984817d268606247cf41098242029c0da81f900a6026404083bb06920d8c40a927f1f721b1440b88070bf65b3402f825d02120c6408b4121814e06d40fc834900a602641b1881524fe02041dd8fb90d8a014409085fb291a042409a840916dd04261a48363102a49fc7dc86c510321ffc40b807f26860d1c37981e125ce1a0c084412180a6014405381b503f20d2404c8363102a49fc7dc86c52eee17ec03f808126120dbcb83817d253a58643418f9e813306d40fc80a70e420d2403f8751067602644a58e0f261231345f58bed0a3638ba04cc05301322534089c2eb03e5026603f8053031207840538335036a07e41a4808107760b4c3398367103620543bc927f2a921bb4b5986c5202e02641818c9681a719cc1a385a90dd9029e05380d3067a0cd459e90171849034e62781b503f2034c1dd80810226312c38a8843102e45e2089c1b501a6029c1dd805300fe043c59e8189011a0782087d30900fd034e053817d08ce3d92053c3bb176a0b3c627805300a201fc0da9547102e206c3bc80a70cb21a0c3b781e10d8a08ac73940a780fe014c053817d1eca04f40fd40a780a201fc1ba8085ae120782040c05301020eec03f86ab0d5e07840c48bb481031d3c029807f0e4a0d2439080811d161a0c1b7808501d902060298209031201fa029c05303c207fc0228c531a6e014c0f08cd90102029c1a487131f66119c5bc40a786921c4c390804500fe2fcc19d86b31f6649345bc80d31a6102060be804518a633641a4805303c21c4c69b872100fa2fcc0ff8fb301022de419a8c9d04ce06d469881f907fe38ba040c1c1253901f638986b323ad014e03f804514061c9c029875700fa14c4259899b249640441d081132362048203ec04518a633641a483bb140601440be8d270e2a26745f9828f05a601f468d86ad2ee2409464e88ef16f101f603f840705720bdc39f83a50101014e03f872700a612cc2fa96210e1d014e0228cd9077606d40228d270e2a) (ReplayFast.packedGroup 6 0x16941a4894f2ed60d9c0e4896f01e60302056c09519f231c4b9d88c3103e02aca6a95a2815731c404a973b1186207c67c80b5020632e2029c053040502a60a280958152003404a8d8f142e57ea04ac0ab182e030c65f8337015a365411580a91ab61ac43898d9b2bda0b3404a92c72a461fe420d82848187003417580c3298235da061c0ad1b2a02ac60b822b0152356c35887130ae233fcaf39480815702ac05ad017001902ae00680ab08ce35da055ccbf1b3602a46ad80ad1b2a1ac42b88713015502b60548d5b001a42cc6cd8d772bf61ab438a95b1197e02ae08f8cfe815302a46ca86bf0bea186c0548d95001a0e7c52388908153029c60b860501dd029e343800c812f122401b408b872a00da03bc6c501d5016e1a491611b25003605a8037001a2e7467f8313000a019c0f7974d008a3904175900b2cf50126115967c802f1c4c35880ad253a4cb4963877d0dfa5fa2006c017006e00340248b9718e233e45858d7103de019c28f812b02d252ec82e4049802e012401b80a700b617545698afd15620d2403e8a9b0d7a01dc28b8b091f822bc4358911d03be2c3a03bc05b014e005c57e85d5006e2cd4587405b802e00dc006806700b62d8cb5a80cf072a147c09596f910ba216403b88132bee2f747e086bd075614cc72b8eb680b700dc00b806700b62d0cb2d8c6503de0e5428f913680b7005c01b834900b607e40f78b9517161d9c1ca851f011615842f392b71dd6025c165830d111d022e0538b351735016e1a48037002e019c02480a723c60d8c2c588171032222442a87b3106a016c5c583950a3e4164afb83f502ce2e0459883b702863f040be87270922133202dc0a706920d8c40d877923c6162c00b8049006e02a428f82d500b6158404594cf1f8212046ba926d1dd502a6053834923c6162c01b801700ce02a42b0817d0116533c3b385332e1a127475693d90bc902a601b801700ce029c1a4836310321ecc0b4812b00b702346ba4049806e00340538679172e31c467c8b0b1ae20d240f7851f0256019c8898362802f00dc00680170cf219fc6c94017802e00dc00682d900420134024974d2df50126024800d002e013401b802105b214c419280a50416016c03b80671c7d0296298953b062e4daa02dc037001a2e5c5988b63172a2a1c115825a8093005c006803705b20084026803700ce0122026c04d00b5012674a959703f500865858ad320962ac454d8b0f08fa0d2418691be802f00dc00680a7002e2c2c5698a8715621c4c33c8349161e1aac1698fb316ca2c247e08af0802f005c0068049004200dc6d280d52b7a07ea024c0a9002e003402480a4815301acacb8d0304350296052961304150296052853125861d5c06a873703f612cc92587a106ca3bd409f87dd073a597cb2c40a58a620592024c0c3019a2974719952d26ee276410389530149005e01b8659002e030c0668a5d1c6654b49bb89d9128e2454103895300ce07bc70d8e4c802f003400b87590d86457200bc00d002e0bf417b813f05da0be402489090e7a5762024c2f70e0e5d3417e82c9009202a426e873d1e6902a617b82ed10961d5c2754049806e137c0708654802f560c29887390e7e12ccb0b95d92552005c17d95090e1601b434f4017827e0bd42fe89bf070256fa006c0170d82003431282d72b063bf409f8048801b02d40548d9b006e02a400b86c1031235d46cb8c7519fa0a3c1188349000e395c5878799001a147c033874306a63ab2054c0171f6e02a415c82f70156062418940ab814e02d400b80a901da00dc36080f1011e02ac5cc8d8b04be2c32078c68b288102ae00b86c1011e02ac5b18cf704be2b4a055c6c70e3e029c169803b22c2561c5a1825f156102a600b80b5014e022c01b867f015602a4076cd7718ca033c0c482d30b4e35ca055c017016a029c3568d5b18b63384689818905a63294a268d5681531c54053884311b6005c05481890112355c62d915919c1022638a848907220c9cac282c3011255ca054c0b5014e2e746ad8cff05a62d92045c5e71a8e15d45c54017816a005c0458b89170e03b45af408b802e00dc05a808b0152305c63b8cff1ab619fcbe2408b85b230546ac8b9b18ea33f468780f101160d248eb8dc71b6602ac1a940a9802e0b6401b80a7009a03b45ee8c7b16c6338433f808b09122d946e480a91b6503b6026801705b200dc053867f01da04241a4834516862eec62d8c611856022c3038b6482134c6c8b0881b0ef230048948d5681db00dc34180fb093e354c8f44017816a005c076923f18be2e4a076c0170ac21afca5a928902f9005e01b80b5014e005c5ee8cfd19fe19fc02686af05ae033c38a8bd32a4633ec24780fb19ed005e16c80b5002e03b45f3810906263712076c6bf05b200dc076810f182a301c8b083a31dae304a087c10f251235d2087c2cb0cfe26748b08dcb1b8a1a0c3a186351ae503b6944901c802f1afc05a8715021203b41a48c7516862eec00b808f18dd03b605a87150212029c0878c15177601348b087210076304c36286830e4a03b2087c0b50e2a042435f8037014e4ea44ce8817148631d42fa880710aa010c36283db2d9e397c12e8319197a023c6c685170e4e1c3c94f90e12a25042660b8d9b18ee2672078d123182902fe12e86a90d8a5dda05ac12f028a015c63840a7816a)))) (q (q (ReplayFast.packedGroup 6 0xee718853f1d6500e631f8036804315ec0014017828a005c395812f013e00dc00b867526e2230c40f88b910aa1c6c395868d004204bc1d5803b00860e540f68003189a0d4c01c404398b2353c23e810301f900ee33a872b07263f9cb0182eb06a6498c90c403987565c8490c40258d565f9a010c017004a04bc50b8037002e033c1ca851d004a008438c812f0cea1cac38d83ab1c160c4c9c083532e4247c2010c037002e19d40018021019e14743bd81ec8043037c00bc0390e56170c00b8057168e00840f78ab4802f1cac04f801680731cac00b8c41013e015a010c05726e2230c40f8719168e310419e8205271202f45df4017802e1cac01b91b729b222dc93f8021156a2b5c7dc805706760cd43628a9f18920c42010c72b062600dcba685c300ce1a347514017806e46dca6c88c3103e005cb228ad7077a0d8200bc037236e1caca6c88c3103e0c4c00b8c4100422efc05e931b18fd00869d492cb185d005e01b91b729b2230c40f8057002e008467395a2804300dc8db872b0626033c5f082790b865d3467280670b124ec47508ea325b614da00bc057006e1cac18980bd2e9a405c1a995ca802b1ae41558080801b049487540038006005c67d8015187a003401095590195003600680950e860086001801719f62b4c00a8c3d006e1ae401c400d806e000c00a8cfd15a6008467b8525091e003401d80671aba3b449d6849e807700dc001809519fa005c67d866515a6008467b8525091e00343ab86c700765aacb6e403b8e7e150c8ad4017802e0052010c0950a66000c0068015012a1d9c67e80370076160c2f0858b004212249d68ce0807702543b3800d0b06005424080210b1600ec2f2973f0e4e14249d694ea807714cc04a4021812a005407d800319f600dc001809519fa30f4391800d0f361abcb858bdc802b000c67e80370006025400a800d0912123c670810b19ed00560018cfd000633e401b80e1019e0e54569851f002a1af44478bdc802b00dc28f8003012a19c41ca800d108a33dc033958d1065000e04a800d2612000c021801518220b2c01b800d012a35c401d85832c260b6432c96ab0042019c28f803e8077000c0218c71002a304423e881b0ef200dc6c480ff1b250056001804301c2364c04a800d2e16000c0218d710e2a0b4c6388721002a05f40548335023e553405f803a8087005400bc0f90129005604a800d002e005463a899318e645841a0834518560bac196946902f246c40218bbb080e3fdc17b82fb13d61ce4b474043802a025463a8c730d8e199c5588017001a27240fc8a0b18dd005600b800d0086365c00a8c13080e3fdc6ab8659006e42cc35691c91ae6030c19a8088802b025400b80431b2e003419d847d10361ae43bc8845002a03fc01b40438692025400b800d046245845878049182a013416c80430d8a5f8c2fa86b90d4245dc422960f1fc640ac6c681f92195012604a8017161e003403486c11fee0a3c3a18037216635740338d750a3e39da00bc00318e2016c6c840038092005c0068003202e30aa024c00318ea1c4c0018bbb0d6608ac19d80171856520417582cb001a19cc0248341065a52840bc825d2c121fcc3fc8885115e1834376838b08321204138809118b501260018bbb0ce60b2c9d491bf061a00da00bc003002e0d1418a83530f7e2eea00bc03700062ac4001801718de0c5404a8353066a0d14006806703f21494b36881710ae316c2c486c3032a26dc74c87411d59005e04a970b0019000e001833b002e013403a80ad012a0d243908713001a00ec8ee95e908d6063402493092af1012619d8361102e1fc4abe881b0ef220643f088890ce6034cab891bf00920f940734003801a01d400b8095182a2fec339803726125eac8b8800280eb003400b80ad012a1c4c35d884525360134053833b261201d2053c095014e1b1400b804d182a1b1c60987252eee523412e97072a9a55145e7873f2595029e00b80ad0086030460a40178176005c0538d5881770254006970b01aa1aac389800d01c20b4c08f80c10d8a312401b86710c0a32bc19480ba81c30254984800c81ab003404a9309012a03540064017812a003400b930901ab5c2c0be4017801a025498486b1001a1c4c00b811f01aa0e6480b8cae81ab02d400180368187003480b8cba818304347dc400385a61ac41a48721091244a47959085114a229c45786cd0d96222441d87e1103e0e34150842b00060d9c20081c901ca20f404d4017816a00341a487211aea0e6400b8335202e32f205ac679006d02b635986ab182900566c580151b1902ae29280368153003480b8cb8812b02a404a800d015633f46c98c750cee1c7439788b9116e230c403927f0ff6207c7dc894f08fa11ac60a9017197a4a9493582172d8102ae056804d015602b402680950cde1c6439788bf111a0b4c61e8b3f01861b141aa8009191102b604a80ad0cde025405687190d5641f436280b502e2030c04a86ab001a1c6483e86c51892025401287190e5e22fc3f180031186207c9c386ab20fa1b3445b927f2986117c2d2871b185632941a4894f091a0d9c0e480c08187446467d40b5812a1c6439788b911121c6c05a8bdd19c257e401b40b5812a1c6439788b90e3602d45dd8c5b067608ac20e40b5812a009438c86ab20fa1b3439788c3103e22dc93f94c308be) (q (ReplayFast.packedGroup 6 0x5b14825940f25324a74be0404b85b229a2005c04505d64b2c9a083070e7e544c04380a701d21ce413980db000a0b6408c968d0a22131c0a0804b001612ac3418dd5015a05ac0349493017e1d642b0948d07f6151c97a8a692f8e5b14a0788b0817f0b64175968d015a1d6c9d885e50d2a5c5c05f80cd267603d406f8e671c8a034208cc4331efd036e1758e3301af0bc4afe4041808a1d6417592cb0e7209cc39f80d701b6160409093d30e2e10e4219804081b7127cb8b92a71efe10cc28640d7808a211494d849e81a3412c8ec40cd819a476c07f91e6819b019c82540bf85364cec32240adab2e544a043c04510960bd439c870e805700ac0534045ab62011202ec6bb017e17ec03286a50d8a0974621404586260112023c0d3127d00f62c5858d005d00ae06181ba80170bac04340058056001400580b5007a0014015868d00ba0b6406b403d800a00ac01e804714e502968758e99130a057c3ee8fe080d3075cb91405fa17a497429f9254800b00ac189800480af381c80280f91ff1001617e802b17aa00ac09e8005093e017c02b4005805614bc05295b10009015e189820b00d243ca002c02b000a0c4c1a98057208a57cc8fb935302b643aa052c02b06260bdc779952d2ba9021e19597230661020e0ee80c480db3b2c29f8ed28057020c298872700da0d94259802b06ee036c951402b810600ac92587570d12454a041c5310e4e01b41b284b3088e0f24041924b0eae4c848a982f511b1020e298872700da0d941e484b3026e04fc01584e12cbe020c04380cd2a5a14349f692ed014a243a036c7270a6255740fd95091f921d64056811d01a201b45ff948c81a314c47e4950903f600ac393842280571c9c2988119005607eca84811d25460ea41d080d1215900ae08c87270a6212cc09f813706ca45ac38782ed09c600acadf40db81b61f74b574119a5121c9c29888bd02321a0c2f9875503f65a3c30a40038176000a09ac0cb012e1bb2099c0972a4501d603a8af4825f3b7c7678e388243583c7f184a6823f544c0278ef2806f0fdc01b4117877200da08ac3cd006d044e1eb8036821f0f5401b410d87a600da085c3d9006d04261ee803681ff0f9401b40fd87de00da07cc3df006d03d61f3803681e70fac01b406780ce00da078c66d006d03be1f1803681db0e5c01b40eb87a200da073c3e9006d039628f803681c7123c01b40e1879e00da06fc3ed006d03561f8803681a7145c01b40cb8cfe00da062c5390b45030e29c92828007156400140c18ab6000a05fc409000502f62ca8002817715f400140ad8af2000a054c5770005029e25d800281470e0c89840a19d060452000c0f50001025619a944c8123049c76d40898e26031200ac0152fc5000622f800080231d6400840858aca323a040c3b1075501d63028ae080df281c761806f02be054c70982451c2901be21f82511f15005e24380368017005c0054045802e0112002c017000901a600b844880bf005c513405d802e2f9a02bc0171869014e35e85fb04ca5a0436b82c0809b17ecb8382370dae017a017cef10005008e1c88036801734340268023175600bc02e804d005e008c5d5800b0006299c6658e69066a36a498d91610d7a205c40f837b100e17ec50b809100ae360c2b2875310220284a59806f00a50136011804d175500be01780231756299c0348ccb05220222034d513005f56c40118bab027a002c0018d830aca4bbc60e82cb199639a461097708047002c001800503de00bcad88ccb1cd2008c042819e805f002c6cf9253201a3202011c00b0006332c7348a55033d002ead88ccb00463074005802f1b3d008e6658023175600bc6cf97e126ba205c03a8b7100d2360a03acccb005e1da4932881080473434026802304ce332c686802f80ea0202011c0951ad2343460e8c0501120cec1658ccb00460bac1a094c106c2360c40f802e812b343404a8da905a63b9c6868ccb00ea4e1a04ac04d1a19022668680891b3e307418a8e69012a285c977899d1b5102566cf8d690ace15c40018d830a5e5bc2044c00b1839016e1b193432d222052026c0951b3e32040268ccb0112016a026c0951b3e028c001857d0976016c2c5855902d60134402405b80b6478a051cd9f012a163402691e2813f578c0014095963a0cec60e8467066a332c6cf80890ea2029c0fc821113c21c84640405d80ba299c05086c304d652743d691e511d61dca02ec0950eaa01749c080031ad2159c6d48d0d012202a204ad3810006343404f80a70129027e6d48d0d1ad24e040018567102202440b58a171b06027ca4a83fb014602a660e899d014f0d2464040a382f209ac07183730d46028c2fd9702813f34346b480030ace21b4465833b202e307204acda91a1a35a42b38091133a307429c953504d623eca80832f25520bcc96481512211024650b92ee811316942c5892724a502069c382d31b5101d619a8815103e51c42048d69102200bc6c194ab190101a61128c8080b707e458e40579a1a05acb348c80801734341a2833b0b4a0b2c9d48817102a49fc02b8d6900b65ed4794884300162eaa02dcd0d068a1bbc97787630966162ca7f925280af205493f8817100e207c68683450676169435a856d005e210c6c186ef0de61d8c8d9858b291e494a026c1f9000901262b4856516fd010e16993cb2635) (ReplayFast.packedGroup 6 0x6fc3ad809d0515021ea148c6c802b00545c84085802a2e3a03bc0151681015e0228087000e003403b805700260214046800b04f648848aa874304a24892046ceab1cc601e413d865901410216022801300ae001c093800d011a07e40f880cf010a019c7558e6300f23b4432c873b0e820264050c0e9014902660228659000e398c17a93c9049e029405d8e8f0f4a1d6cb71836d2d3a5c8404c8c2e811b015c09385a502fa16fc44087b300ce05a202bc057001600a202bc00b001a455400980571d5602ac06980d502120b0c1218111019e2abc912921b012a46643208b0280ef021c001c0132a260034001805700ee09ec03380791d1e093c7314077808a001c91091d11d561d0c0564057801a00a40464003aa2600342d2817d0586000c0148dd11fd63aac0b1811101a6033c5578335253a1c8404a954d24e61aa403b8b0280070114a89800d0b4a05f400380bf2a5a015c05092630152446c3a18002815309ec2d281f1279238f405d85890b1a511c01197208143011400392211fd63aac87e873b0e8613c40af81730151015e08280a0800701140069513000e1cec2788173015213dc48f926309f6019c02b8ed30256163400193c8817f544c00685a5018e02fc9109003018a3b4205fc0bf008a1c9c7f5904f1d5648940aa80f90152486c2778172817f02fc13d40c7808a001c32c8743032201e491080c5ad4a41aa05fcfdb08d102a613d919901523aaa056c253244902a61259224814b02948da8251049e39d49b68384814b091412182411daa4db48f4409987323ad2046ceab22aa09348e8408780160034009808712e605fc7558045000e019c559808d24421d0c91280cb162d02360338ad501aa0424912921b22aa093412180952332190458a4087808a004c006800b2c2614cc32c808704f63aac910810924364554126824323a2466432087a4810f019c03c8eab01ca498a03cc045000e3b543a18ed080e70394055806280b70394756402f8d5a04d2012c04500ce01b46fe87431c11005600a817d0ad201c200ac025002a00bc634403380b61d9436d85ba805f3604067833d06924c6c40d8779102e201cb17802f00c601c40058ef7196500be06782d3007a352c065821c802b0114067833d0026002c0069263005e0b4c065931b102e206c4338779006603ec00a86b90bea01e424094190dda46fc8bb8e870d5a01cc1188067160501e602280710a66004c393899f1ea20fec7c195752c5a00e438789f5086a12aca0294ce8067018c019820b01c643f4a7090de805f033c6368cb5160a07bc13140258e26033c19e80250d560b4c8ee808d155d00960178063008a1d9c38980cf18da2c140f794ef1d4a0092039c0450ece2ee49468c5880e3011429987270ece02a405380bd276500be06781f50e260cf40388c6d23c653bc2c5858d005d01c606781f5067a0262017c02f004901b606580671c19017e0458ec8809b019c0658ed48097032c05a8b1a8093011411e95b50e123afa020c0e701d63b0200dc01b01fa03bc0898eb08037006c75d81151d8d00ee923810d1da90086010804100760124073806d1c6d0126919853f216100ee07e80ef0075010602080fd01de3ae2020ced301ce48ea010c12f1bc603fc02f401b81fe042c9184007803600340248013000e001401091f12d36011411b80791275008600d800d0092004c74c8007021a03fc07391f323ea47eca3186410396471a00dc049001a004c003823d2d35001e0258006801b002c1a94007801a0364024804100263a0c0528021000e0abc00d4021808a004c06e80c90092010403880f7094e013416c91f523ee2bcc010873d256d01c68fd8245229d013606e80c90092010400984a71d32037c8fa400d8092012c0388073001a021c00382af238e5d9c11a804d2095021e020800502fa08bc118808700923734020858d162e2b544ce80531539021e2c68b1480e3036406e8041018a01c2039c0d901ba0104062800d00e601c2006c0411d0603640258049001a0292039c58d156501c602491f900974b2c1a9404980264b2c13d806700960124ae682f71f6e5c640384049a5960b645d880491d0901c6965804112e6127c74f80172e41012e9658071008a4b2c617800524c6022c020897301a6004c05a8ea31d423a6c39e83ab00e626dc025407384f625cc9e4975b041607c40958df480e3019c13d406980d201c475480f5243901c6070810d1d5901a690a8ea702124842025c2d9259630bc5d8822b227e012616682cb27b90106487804480373a648a7824d238d004eba6804500d6002c1a98d5d2b2e01c4039844302620014393801d00360324063823703060bec38680132e5601047d2913b14f62cbc09280e5004e1d0c87f404184f6498c9e48bb10256189a019c0cf00660802005c00b00120b62005c00b015a03a44ad400b808a0bac005874305ed002e17597d1008a03a41758e3325961ce4139800b0d124af406b95132c7a001408f81408017002402282eb25961ce4139873f2a264d0404380e901b60464b468005014e02b432c82d900165a5c020875b2762179435497170092012c57996c520961f6c6e48b4a80830114005871706820bacb4b92cb26821cfca898087014e03a439c827301b6001408c968d0a22131c2558683015a1d642b08041291a051c1fd804b2f8e))) (q (ReplayFast.packedGroup 6 0x15c80782cd176101961058b4b06a1016e1a9805905b2403c092805b26a6431c86f824f2205016e7ee8fef049e3f1a02cd7d527b9015e03380cb007d015607b80c2802f005c67180971a09014e0fc897b29a1012600e8022806f00140be4001802600dc00e80010d8e3114005800d156e00146198c6d068a008a01dc00518d900e600280ce806f00dc00086c701e22adc005800d0026019c61983451d5d00de00086c7188900063638001000a033c009800d001603c456d94fd0053019c0728eaf003a3ab2000c001067609d41a486c705960d8412a88190fc203c4118834905b2187c12c80292fc600348bb402980ce2c6a000c6c7000200a400595a080531b1c36280010462001419a833d0692187ca6286bd007208ec0148353196a00dc28d919b003a1e6401d83c1199100e65468c49022100de5ad80d102fd0006363803900022a8c02980370092023c60c404983f2012201bc661006d014e33086bb006f300c2738036800300e433080010d7a00ee11883490c3e0a3c8cf8e5b0b6d00e6000879906921b1c30f86c518361af4118828f00520d4c664919f225e093c04a4037800a3032000c3490c3e1b1400e82310002003400995591226466c7378f830212465a011c06700b5000636286c700021c7c118801d0692187c60d8b1b298a08ec0028d8100520d4c664919b012a0b9428d8ef91b3a07bc068839a800317bc32c83490e3e08c4000805500b25e22000c03904620d2402983090e2617bc01d82e505d20b9c118865906921b3c368871f004618b444c8897111a222c40f883911be0d841b1894f05a2072405b80af02b2056c0fc887b0b26022400080368047050c011801d0cb20edc288850f0b16029c8f195e9129e071405b82d111b623740f781590136219c3f082570f7608b40b78a510a91014e38985ef007200ec17482e7046219641a486cf0da21c7c3fe88010efa1ffc444888d11c62064874894f06c20d8c16881c9022e02e411680ed0c1500ee38f88b30ffa58c201cc023003a0d2438f84ab0dfe08c4b18830b1002162c446978721d100a616e920b295e09ac99e870b0655001e8048006804702a4003402185ea001a00ed167000d006e00280070046007400d8443013a459c1d580390c82008401480570076014c74480df23b1015e8d180df1ce100ee010801b0886027401183ab0076090472e403b8052007406f80568053001c010801b22ce110c00e809d00460eac01c86411d6e4694b3880070036110c011809d0756459c00e80390c82014a010c0070036459c221801d013a008c1d580390c820084014803b01fe3a44029c2d9255e54e47ff8a0100a500ee014801b013a008c221801d0cb201e403380748053007403f80568047008c10585810d760312011c007003602b4b72401d800a001c083801b256a459c050801d29d61422010c0db05a63ba46b380231b01007600e846f1e160354003801b05b2110c04e9167004200a4005800d01ba474c07a8e8680530084003801b08860b64083801d0c7218cc8b3800b001a0fe4014814b00c900a6744903f23b647340ae827a80430074831801b05b21904221904b000e459c072903c803b001c00d92b522ce0284284401b800e006c01485db27e60264b72948a80371e64064820b003a162405d81a90076110cbb6801b17fe0082018c06b26a6341a00ec00701e600a40648e8304161e6404c85150142036498780c12e0e03a411b801d006217fc17692bb11920bec3ad812703621aa4255817d01f23a0ca87900f1762498c6178233210219ccad040c1800e00a400580d90f32026405085fb27621d6c32786530d2213cc22183ab1f7a0fe406082f5029a03ba079c0c90416405c01480d9000e00a4064809904160284add80f9136e043452d8fdb28d24aec3cc83b3021617ec79a86bd0d4a1c3c0d9970709e203cc13e410d800e082c17a96352ea643447ed97ce82170284085837f13520e1a085c9f501f702ec79a40ef86a603cc073c0fb01ce03bc07f8eae81cf3aac073922481f7484c75380fd243103ce226827b1ca65c82014c029014202fc055875504163f6c07981b1052903ce05080bf01563f6c10580292f9e111c05080bf0156082c2fd800f0fbe43445954029800a00a2024cbc3007a478a014c0a1017e02ac0148f0b087611cc23780490ca100a60508028806b01cc07d8b16805302fc22182d901561d5474180f9001600d4085802923aa03cc8e8403580160b648258073006a019c11b96a11d5a3994725822b1761042e74891e701fa47b2041c759260500eeadd80828037001c01c9167003600ea060c0210181005e071801719d102367ff82d902360c8c04641058156179207dc0e301a62c1207cd60f27fd03de09192f881af03dc06b80df021e3aa207bceab2436042491040d79d5a042c90e40298052035a020c0ad000d00ee07b8041007503de75a923d01f248aa070c35301c248e490980eba4c6034c4b940e186a6037491080f51d550376931808b185d036e067808b00463392022c189008900fe01f804481b314c402240d7857a0112047c08f008903567e0804481a35c2c02240cda8420112064d6130089031e4228044818b52d402240bf8e8a0112056c73f008902ae3b3804481531ce402240a58e4e0112050c72500890276341804481331d04022408d936e) (q (ReplayFast.packedGroup 6 0x74005800904f6010407280670cb2029400d809d088e016c01a800700a6009409593c880130014001800b001204440088015155202c456c809d15ae022c00683372d6e2a5400c80d1008e2b52006c0150012001455480030cb200440588ad9013a2b5c04586ab0e2a002c088800d0026008456780310ae2007c753824d258d0086554872105ca1aec02e803f28be2a0200fc005001200540018aa901622b6404e8ad70d56004438a86590ae204ca00ac00b0012044400282d3066a4c6c40d8779005e005400f916115ed007e0028003002a1a24005800902220cd416980110e2a01341ad8573133a007c01080d51542169c54840218016044419a800505a62c542d38ab2803f00442b980050016002408883352636207444180d301c6419200ac00500160024088833526362074441881524fe000c00d809d002a0084354874d0d56503c00f803f01aa00f454480328043002c0048111066a001416980110e2a000c00e8659253a010c2b080370902033200fc009000a1aaca0780d516250056005800902220cd40028003003a1964006801300ae0a9c01880431d4e037c90a40118016002408880050072009c169833502064584390954d24e6206c016825d0d8a1de42fd92eb005e00aa004c00d00260014001801d00ce008c756803900c20b4c74382d91ffe03540cc8eab01ae01fc7538031008a4a8a002c00d0016004c0028039000601640248ada800b0084004801b001a002c009800300b2196400e809d00a200c403483c90c660014008801524ee012c038801f02222adc153903b151900160188003003a002c02c800d0026127c02f8af3000a019c756401180060074052800b0b06031c7d781052e2e004402a80bc8043002400d800d0016004c0018059003a0274223805100521a1c01f858900a6568416c86a900d219041e496050076013c08284450146008410c403b806e0184825929c8053002c00480590006027432c801524ee007c58d8111156e2a3417287210ae601f4551805d01aa0c6c58b401f801a004c0144009803e018c07880090075018e00f800d0016004c00180f100b200740118009156d00d675d801d1d6d007e00f800b1f8a0034009800300922c7a00cc01901f50016002803480c300140394007800a001a02fc00501c1016e00280dc802b001400a4057800a01d2029c0050101014600297b8809f0064a78404d80324eb2025c0052b3d01060029262807f006494d4031800a0eaa016c005160500ae0028aee804f0014557401f800a3612007c0e5001d00660208002802f1a24001400f80ce003cb8181311db9003e8f78b2d007d0026000823106923ee489e88dd0dfa3bba001c003001203a4b83827b06a6003c00b806b051a44ec8258aa323aa19cc3cc8a9e802f002400780e906a6000c13d900e801f001407497071ffe4e6c16c87a526f6490c15780a10036020c01687e500564c7a004c0030012002c13d400980120b64007806b05461732007c0090f32396c001804b2bdd0026009895a80070024093805b0012049ca898009004e04ac093800f00b24f240648973000638f4071801301960024093804d0122071c7614003800a006400481270b12005c24f8002801f0324009900f00320024013812b1fb6003c0298b6a80330024013812d025604a4093803105a6014c027801b00ae016c028951312b600649e48fc500d6501c3338f5f0c32477c8c0914d185e132c1c7801f073202cc3c5809280b7544c1a940578036088417d405182c24752027c03100a6009c38a8009024e015c027835300a2001416980131bf6247c0dc85830b1225cc075972103f2216c873833b00f22ec202bc03105a6014c00480270256049ca8983532792437c092900e80a70024013812b024e4e6c72d8057001e544c17d93c905de054406597c8806300c40278053001e015e0648fda801f0024093800f26f64e6c02b806f0c42054202bd39b1ffe01ac0809135011a06da029c05906a60146009900e809f018400440318012049ca89800500620024013812b16921c545ad9277012a55349248bad04ba1b14064817d23ba1aa4bbb40318012009c0958b4906921c84161803116b649dc17280c9169601941178ef8806303a40648064804f0014067803105a60054002803105860024093804f2ec6033c1698c6d1b020d2480b8353196a009c0af8125016a3aba013c00505ca033c19a83490e42580477c8001045e361400d8026806300140648053019e018c0fc817d0012049c02797630062021c03d8051202e30a2018c0050192014c067806303f20024093800f06920d9c40a927f2d6602ec02b805b003600c407c823b04f9016e04f835321bd015e0938e3d1cb606f49ed8fdb2035014e00280cf00c607e40048127009e5d8c1058077002a0214339836b0692396c881404f800a0b648318005019e0294005800d0026016c06492631d0e47540be806301fa014a004c0570012013c02b80a50026017c022800506a6019c065806d1d5e001c06e8eba80bf001405280c902fa016c0098353009e032c0338eaf24c63f1402f8799185d01e63398667185e4cc47e2405b800a145403980ab017d013e005800500b20d4c0528067002603247578dff201e00847ed94e11c86039c5a58dd5009e576ca3340578016016c16c8005019201cc009800d0016) (ReplayFast.packedGroup 1 0x400280168003002c004827b00820394001801d0cb2004c04e8fc52ab2000400782c32079001600980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38463 : (runProg 6 (evenMask 217) (s38463,get4 s38463 0) p38463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h91 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7158,(R u1 Z4 1)⟩,⟨Z783,(R Z4495 u100 100),(R Z7743 u28 28),Z783⟩,⟨(R Z1897 u53 53),Z5263,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3760,Z7320,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,(R (R Z4738 u76 76) u96 96),Z1100,Z1100⟩,⟨Z2030,(R Z5497 u91 91),Z2030,Z2030⟩,⟨(R u20 Z2686 20),Z6822,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3995 u76 76),Z7458,(R u71 Z366 71)⟩,⟨Z1355,(R Z4862 u76 76),Z1355,Z1355⟩,⟨(R u107 Z2230 107),(R Z5632 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6900,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z644,Z4247,Z7586,Z644⟩,⟨(R u65 Z1700 65),Z5004,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),(R Z5776 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z7028,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,Z7197,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4547,Z7787,(R u65 Z851 65)⟩,⟨Z1945,(R Z5310 u120 120),Z1945,Z1945⟩,⟨Z2619,Z6759,Z2619,Z2619⟩⟩,⟨⟨Z293,Z3825,Z7348,Z293⟩,⟨(R u7 Z1141 7),(R Z4779 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z5530 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6844 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4031 u76 76),Z7483,(R u65 Z430 65)⟩,⟨(R Z1473 u61 61),(R Z4896 u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,(R Z5664 u100 100),Z2258,Z2258⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6928,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z676,(R (R Z4359 u91 91) u120 120),Z7605,Z676⟩,⟨Z1746,Z5037,Z1746,Z1746⟩,⟨(R u107 Z2440 107),(R Z5844 u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3412,Z7056,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7243,(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z4639 u120 120),Z7815,(R u20 Z971 20)⟩,⟨Z1963,(R (R Z5437 u91 91) u96 96),Z1963,Z1963⟩,⟨Z2649,(R Z6783 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z3863,Z7396,(R u7 Z317 7)⟩,⟨Z1177,(R Z4818 u76 76),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5566,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2816 126),Z6864,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4079,(R Z7513 u82 82),(R Z488 u76 76)⟩,⟨Z1553,(R Z4956 u91 91),Z1553,Z1553⟩,⟨(R Z2316 u61 61),(R Z5696 u100 100),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3116,Z6965,Z3116,Z3116⟩⟩,⟨⟨Z705,Z4404,Z7641,Z705⟩,⟨(R Z1790 u43 43),(R Z5217 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2481,Z6325,Z2481,Z2481⟩,⟨Z3447,(R Z7082 u82 82),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,Z7273,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4683 u120 120),Z7852,(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5461 u91 91) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2670 20),(R Z6800 u82 82),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z334,Z3885,Z7436,Z334⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z4839 u76 76) u100 100),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2180,(R Z5600 u96 96),Z2180,Z2180⟩,⟨Z2885,Z6884,Z2885,Z2885⟩⟩,⟨⟨Z559,(R Z4203 u96 96),(R Z7549 u82 82),Z559⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z4981 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2348,(R Z5735 u120 120),Z2348,Z2348⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6992 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4451 u96 96),Z7713,(R u71 Z745 71)⟩,⟨Z1829,(R Z5241 u96 96),Z1829,Z1829⟩,⟨Z2501,Z6720,Z2501,Z2501⟩,⟨Z3510,(R Z7128 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7168,(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R Z4507 u100 100),(R Z7750 u28 28),(R Z806 u76 76)⟩,⟨(R u117 Z1905 117),Z5270,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,Z6744,Z2582,Z2582⟩⟩,⟨⟨Z247,Z3776,Z7326,Z247⟩,⟨Z1112,(R Z4745 u76 76),Z1112,Z1112⟩,⟨Z2042,(R Z5513 u96 96),Z2042,Z2042⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6831,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4002 u76 76) u100 100),Z7463,(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),(R Z4876 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2236 107),(R Z5638 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2961 121),Z6912,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z650,(R (R Z4319 u91 91) u96 96),(R Z7590 u28 28),Z650⟩,⟨Z1706,Z5010,Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z5817,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7202 u82 82),(R u65 Z29 65)⟩,⟨(R Z859 u82 82),Z4566,Z7792,(R Z859 u82 82)⟩,⟨Z1949,(R Z5421 u91 91),Z1949,Z1949⟩,⟨Z2633,Z6766,Z2633,Z2633⟩⟩,⟨⟨Z297,Z3829,Z7364,Z297⟩,⟨(R u7 Z1148 7),(R (R (R Z4800 u76 76) u91 91) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5536,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2772,Z6849,Z2772,Z2772⟩⟩,⟨⟨Z444,(R Z4043 u76 76),Z7488,Z444⟩,⟨Z1490,(R Z4924 u96 96),Z1490,Z1490⟩,⟨Z2262,(R (R Z5669 u100 100) u120 120),Z2262,Z2262⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6933,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z682,(R Z4372 u96 96),Z7613,Z682⟩,⟨Z1758,(R Z5044 u120 120),Z1758,Z1758⟩,⟨Z2456,(R Z5860 u120 120),Z2456,Z2456⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7253 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z977 20),Z4650,Z7827,(R u20 Z977 20)⟩,⟨Z1969,(R (R Z5443 u91 91) u100 100),Z1969,Z1969⟩,⟨Z2658,Z6787,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3873,(R Z7409 u82 82),(R u71 Z321 71)⟩,⟨Z1191,(R (R Z4823 u76 76) u120 120),Z1191,Z1191⟩,⟨Z2151,(R Z5574 u120 120),Z2151,Z2151⟩,⟨Z2832,Z6868,Z2832,Z2832⟩⟩,⟨⟨(R Z515 u43 43),Z4095,(R Z7517 u82 82),(R Z515 u43 43)⟩,⟨(R u63 Z1560 63),(R (R Z4963 u91 91) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2321 u61 61),Z5710,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3120 u122 122),Z6974,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4422 u96 96) u100 100),(R Z7690 u28 28),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),(R Z5223 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2486,Z6513,Z2486,Z2486⟩,⟨Z3454,(R Z7090 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z163,Z3737,Z7278,Z163⟩,⟨(R u117 Z1056 117),(R Z4698 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),(R Z5467 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2674,(R Z6804 u82 82),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),(R Z3927 u100 100),Z7443,(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R (R Z4844 u76 76) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2187 u122 122),(R (R Z5605 u96 96) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2900 u64 64),Z6888,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4210,(R Z7559 u82 82),(R Z572 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4986 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),Z5741,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7004,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4464 u96 96),Z7725,(R u71 Z751 71)⟩,⟨Z1834,(R Z5247 u100 100),Z1834,Z1834⟩,⟨Z2505,Z6725,Z2505,Z2505⟩,⟨Z3522,Z7139,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7179,(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4526,Z7769,(R (R Z810 u76 76) u96 96)⟩,⟨Z1924,Z5286,Z1924,Z1924⟩,⟨Z2589,Z6749,Z2589,Z2589⟩⟩,⟨⟨Z270,Z3783,Z7335,Z270⟩,⟨(R Z1126 u94 94),(R (R Z4769 u76 76) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,(R (R Z5518 u96 96) u120 120),Z2048,Z2048⟩,⟨(R u117 Z2748 117),Z6835,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4011 u76 76),Z7470,(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z4881 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2240 107),(R Z5645 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6920,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,(R Z4339 u91 91),(R Z7594 u28 28),Z654⟩,⟨Z1723,(R Z5018 u120 120),Z1723,Z1723⟩,⟨(R u63 Z2415 63),Z5823,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3376,(R Z7043 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R Z7211 u82 82),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z4578 u120 120),Z7801,(R u20 Z926 20)⟩,⟨Z1953,(R Z5426 u91 91),Z1953,Z1953⟩,⟨Z2640,Z6771,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z3833,Z7372,(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z4805 u76 76) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),Z5544,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z2789 62),Z6856,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4063 u91 91),(R Z7494 u82 82),(R Z464 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4929,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2271 107),(R Z5682 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6937,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z689,Z4380,Z7623,Z689⟩,⟨(R Z1762 u100 100),(R Z5208 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2463,Z6029,Z2463,Z2463⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7261,Z88⟩,⟨(R u20 Z986 20),(R Z4662 u120 120),Z7833,(R u20 Z986 20)⟩,⟨Z1974,(R (R Z5448 u91 91) u100 100),Z1974,Z1974⟩,⟨Z2662,Z6791,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z326 71),Z3877,Z7415,(R u71 Z326 71)⟩,⟨(R u20 Z1199 20),(R (R Z4828 u76 76) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2160,(R (R Z5588 u96 96) u100 100),Z2160,Z2160⟩,⟨(R u63 Z2843 63),Z6874,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4103,(R (R Z7527 u28 28) u82 82),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),Z4969,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2334,Z5715,Z2334,Z2334⟩,⟨(R u62 Z3193 62),Z6980,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4427 u96 96),Z7700,(R u7 Z722 7)⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨Z2490,Z6581,Z2490,Z2490⟩,⟨Z3469,Z7098,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3750,Z7290,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u117 Z1067 117),Z4703,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R Z5482 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2678,Z6810,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),(R Z3974 u76 76),(R Z7447 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z4851 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2219 107),(R Z5612 u96 96),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2936 57),Z6892,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z621,Z4223,Z7572,Z621⟩,⟨(R u1 Z1672 1),(R Z4992 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z5762,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3323,Z7010,Z3323,Z3323⟩⟩,⟨⟨Z771,(R Z4474 u100 100),(R Z7733 u28 28),Z771⟩,⟨Z1838,(R Z5252 u100 100),Z1838,Z1838⟩,⟨(R u57 Z2515 57),Z6731,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,Z7145,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7192 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),Z4531,Z7774,(R u1 Z825 1)⟩,⟨Z1935,(R Z5295 u120 120),Z1935,Z1935⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6754 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z288,Z3792,Z7340,Z288⟩,⟨(R u7 Z1132 7),(R Z4774 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5525 u100 100),Z2055,Z2055⟩,⟨(R u117 Z2758 117),(R Z6839 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4023 u76 76),Z7477,(R u65 Z422 65)⟩,⟨(R Z1469 u61 61),(R Z4887 u76 76),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2254,(R Z5657 u100 100),Z2254,Z2254⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6924,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z663,(R Z4348 u91 91),Z7600,Z663⟩,⟨Z1729,Z5031,Z1729,Z1729⟩,⟨Z2431,Z5830,Z2431,Z2431⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7219,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4584,Z7808,(R Z966 u84 84)⟩,⟨Z1957,(R (R Z5432 u91 91) u96 96),Z1957,Z1957⟩,⟨Z2645,Z6777,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),Z3859,Z7388,(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R Z4813 u76 76) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5560,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6860,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4071 u96 96),(R Z7499 u82 82),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z4952 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,(R (R Z5690 u100 100) u120 120),Z2295,Z2295⟩,⟨Z3106,(R Z6950 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z701 u94 94),Z4396,Z7628,(R Z701 u94 94)⟩,⟨Z1768,(R Z5212 u91 91),Z1768,Z1768⟩,⟨(R Z2477 u64 64),Z6245,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,Z7266,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),Z4668,Z7844,(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1981 7),(R Z5454 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2666,(R (R Z6796 u28 28) u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z330 71),Z3881,Z7421,(R u71 Z330 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z4833 u76 76) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2171,(R (R Z5593 u96 96) u100 100),Z2171,Z2171⟩,⟨(R (R Z2876 u120 120) u127 127),Z6878,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z551,Z4115,(R Z7539 u82 82),Z551⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z4974,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R Z2344 u125 125),(R Z5729 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3207 126),Z6986,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4440 u96 96),Z7707,(R u71 Z736 71)⟩,⟨Z1825,(R Z5236 u96 96),Z1825,Z1825⟩,⟨Z2497,Z6716,Z2497,Z2497⟩,⟨Z3475,Z7104,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,Z7298,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4724 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5488 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u20 Z2682 20),Z6815,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3984 u76 76),(R Z7452 u28 28),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4856 u76 76) u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2223 107),(R Z5626 u96 96),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,Z4232,Z7581,Z631⟩,⟨(R u65 Z1692 65),(R Z4997 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2380 126),Z5768,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,Z7023,Z3335,Z3335⟩⟩,⟨⟨Z777,(R Z4486 u100 100),(R Z7738 u28 28),Z777⟩,⟨Z1844,Z5258,Z1844,Z1844⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7153,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7163,(R u1 Z5 1)⟩,⟨Z788,(R Z4496 u100 100),(R Z7745 u28 28),Z788⟩,⟨(R u117 Z1900 117),(R Z5265 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6741,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3762,(R Z7322 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,(R (R Z4739 u76 76) u100 100),Z1101,Z1101⟩,⟨Z2035,(R (R Z5509 u96 96) u100 100),Z2035,Z2035⟩,⟨Z2694,Z6825,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z367 71),(R Z3996 u76 76),Z7459,(R u71 Z367 71)⟩,⟨Z1358,(R Z4863 u76 76),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R Z5633 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2955 121),Z6901,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z646,(R Z4315 u91 91),Z7587,Z646⟩,⟨(R u65 Z1701 65),Z5005,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z5777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7029,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z7198,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4548,Z7788,(R u65 Z853 65)⟩,⟨Z1946,(R (R Z5418 u91 91) u96 96),Z1946,Z1946⟩,⟨Z2620,Z6760,Z2620,Z2620⟩⟩,⟨⟨Z294,Z3826,Z7350,Z294⟩,⟨(R u7 Z1143 7),(R (R Z4781 u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5532,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6846 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4038 u76 76) u120 120),Z7484,(R u65 Z431 65)⟩,⟨Z1484,(R (R Z4901 u76 76) u120 120),Z1484,Z1484⟩,⟨Z2259,(R Z5665 u100 100),Z2259,Z2259⟩,⟨(R u57 Z3033 57),Z6929,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z677,(R Z4363 u91 91),Z7607,Z677⟩,⟨Z1755,(R Z5039 u120 120),Z1755,Z1755⟩,⟨(R Z2451 u127 127),(R Z5850 u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3413,(R Z7058 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7244,(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z4640 u120 120),Z7823,(R u20 Z973 20)⟩,⟨Z1965,(R (R Z5438 u91 91) u96 96),Z1965,Z1965⟩,⟨Z2651,Z6784,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R Z7398 u82 82),(R u71 Z318 71)⟩,⟨Z1182,(R Z4819 u76 76),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5567,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2818 126),Z6865,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,Z4083,(R Z7514 u82 82),Z493⟩,⟨Z1554,(R Z4958 u91 91),Z1554,Z1554⟩,⟨(R Z2318 u61 61),(R (R Z5699 u100 100) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3117,Z6966,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),(R Z4411 u120 120),Z7654,(R u7 Z707 7)⟩,⟨(R Z1791 u43 43),(R (R Z5219 u91 91) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2482,(R Z6357 u82 82),Z2482,Z2482⟩,⟨Z3449,(R Z7083 u82 82),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3732,Z7274,Z141⟩,⟨(R Z1049 u53 53),(R Z4684 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R Z5462 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2671,(R Z6801 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z3886,Z7439,(R u7 Z335 7)⟩,⟨Z1235,(R (R Z4841 u76 76) u100 100),Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R Z5601 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2888,Z6885,Z2888,Z2888⟩⟩,⟨⟨Z561,(R Z4206 u100 100),(R Z7550 u82 82),Z561⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4983 u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6993 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4452 u96 96),Z7714,(R u71 Z746 71)⟩,⟨Z1830,(R Z5242 u96 96),Z1830,Z1830⟩,⟨Z2502,(R Z6721 u28 28),Z2502,Z2502⟩,⟨Z3512,(R Z7130 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,Z7170,(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4514,(R Z7759 u28 28),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),Z5271,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2584,Z6745,Z2584,Z2584⟩⟩,⟨⟨Z267,Z3778,Z7329,Z267⟩,⟨Z1118,(R Z4746 u76 76),Z1118,Z1118⟩,⟨Z2044,(R Z5514 u96 96),Z2044,Z2044⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6832,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z387,(R Z4006 u76 76),Z7464,Z387⟩,⟨(R Z1363 u28 28),(R Z4877 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2237 107),(R (R Z5640 u96 96) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2962 121),Z6913,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,(R (R Z4322 u91 91) u100 100),(R Z7591 u28 28),Z651⟩,⟨Z1712,Z5013,Z1712,Z1712⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3372,(R Z7039 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7204 u82 82),(R u65 Z30 65)⟩,⟨(R u20 Z877 20),Z4567,Z7798,(R u20 Z877 20)⟩,⟨Z1950,(R Z5423 u91 91),Z1950,Z1950⟩,⟨Z2635,Z6767,Z2635,Z2635⟩⟩,⟨⟨Z298,Z3830,Z7365,Z298⟩,⟨(R u7 Z1149 7),(R (R (R Z4801 u76 76) u91 91) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5539 u120 120),Z2083,Z2083⟩,⟨(R u62 Z2783 62),Z6851,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z453,(R Z4044 u76 76),(R Z7490 u82 82),Z453⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4925 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2264 u43 43),(R Z5670 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨Z683,(R Z4374 u100 100),Z7614,Z683⟩,⟨(R Z1759 u100 100),Z5045,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2458,(R Z5866 u120 120),Z2458,Z2458⟩,⟨Z3425,Z7063,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,(R Z7254 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z4651,Z7828,(R u20 Z980 20)⟩,⟨Z1971,(R (R Z5444 u91 91) u100 100),Z1971,Z1971⟩,⟨Z2659,Z6788,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z3874,Z7412,(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R Z4824 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2154,Z5575,Z2154,Z2154⟩,⟨(R u63 Z2833 63),Z6869,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z517 u43 43),Z4096,(R Z7518 u82 82),(R Z517 u43 43)⟩,⟨(R u63 Z1566 63),(R Z4966 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2323,Z5711,Z2323,Z2323⟩,⟨(R Z3121 u122 122),Z6976,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4423 u96 96) u100 100),(R Z7695 u28 28),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z5224,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2487,Z6525,Z2487,Z2487⟩,⟨Z3455,(R Z7092 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3738,Z7283,(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1058 117),(R Z4699 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),(R Z5468 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2675 20),Z6807,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z339 7),Z3947,(R Z7444 u28 28),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2188 u122 122),(R Z5609 u96 96),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2903 u64 64),Z6889,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z599,Z4211,(R Z7564 u82 82),Z599⟩,⟨Z1659,(R (R Z4988 u96 96) u120 120),Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z5745,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3317,Z7005,Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4469 u100 100),Z7727,Z758⟩,⟨Z1835,(R Z5248 u100 100),Z1835,Z1835⟩,⟨Z2506,Z6726,Z2506,Z2506⟩,⟨Z3524,Z7140,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7185,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4527,Z7771,(R u1 Z814 1)⟩,⟨Z1925,Z5287,Z1925,Z1925⟩,⟨Z2598,(R Z6750 u82 82),Z2598,Z2598⟩⟩,⟨⟨Z272,Z3787,Z7337,Z272⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4770 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2052,(R Z5519 u96 96),Z2052,Z2052⟩,⟨(R u117 Z2749 117),Z6836,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4018 u76 76),Z7471,(R u65 Z415 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z4883 u76 76),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u107 Z2241 107),(R (R Z5650 u96 96) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6921,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z656,(R Z4340 u91 91),(R Z7595 u28 28),Z656⟩,⟨Z1724,Z5019,Z1724,Z1724⟩,⟨(R Z2423 u43 43),(R Z5825 u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3380,Z7044,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z7216,(R u65 Z34 65)⟩,⟨Z943,(R Z4579 u120 120),Z7803,Z943⟩,⟨Z1954,(R (R Z5428 u91 91) u120 120),Z1954,Z1954⟩,⟨Z2642,Z6772,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z307 7),Z3835,Z7375,(R u7 Z307 7)⟩,⟨(R u71 Z1165 71),(R (R Z4806 u76 76) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5545,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z2790 62),Z6857,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4064 u91 91),(R Z7496 u82 82),(R u90 Z472 90)⟩,⟨(R Z1499 u125 125),Z4931,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2274 107),(R (R Z5684 u100 100) u120 120),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6940,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z691,Z4383,Z7624,Z691⟩,⟨Z1763,(R (R Z5209 u91 91) u96 96),Z1763,Z1763⟩,⟨Z2467,Z6057,Z2467,Z2467⟩,⟨Z3434,Z7071,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,Z7262,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),(R Z4663 u120 120),Z7834,(R u20 Z989 20)⟩,⟨Z1975,(R (R Z5449 u91 91) u100 100),Z1975,Z1975⟩,⟨Z2663,(R Z6793 u82 82),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z327 71),Z3878,Z7418,(R u71 Z327 71)⟩,⟨(R u20 Z1200 20),(R (R Z4830 u76 76) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2161,(R (R Z5590 u96 96) u100 100),Z2161,Z2161⟩,⟨(R Z2848 u53 53),Z6875,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z547,Z4104,(R (R Z7529 u28 28) u82 82),Z547⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z4971,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2336,Z5725,Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6981,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4431 u96 96),Z7701,(R u7 Z723 7)⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨Z2491,Z6593,Z2491,Z2491⟩,⟨Z3470,Z7100,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3752,Z7294,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1070,Z4704,Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z5483 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u20 Z2679 20),Z6811,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3975 u76 76),(R Z7448 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z4852 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),(R (R Z5614 u96 96) u120 120),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2937 57),Z6893,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z625,Z4226,Z7575,Z625⟩,⟨(R u1 Z1674 1),(R Z4994 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2367 62),Z5763,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨Z772,(R Z4475 u100 100),(R Z7734 u28 28),Z772⟩,⟨Z1839,(R Z5253 u100 100),Z1839,Z1839⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7146,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7193,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z4535,Z7777,(R u1 Z827 1)⟩,⟨Z1937,(R Z5300 u120 120),Z1937,Z1937⟩,⟨(R (R Z2611 u82 82) u122 122),Z6755,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨Z289,Z3817,Z7341,Z289⟩,⟨(R u7 Z1135 7),(R Z4776 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5526 u100 100),Z2058,Z2058⟩,⟨(R u117 Z2761 117),(R Z6840 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4026 u76 76),Z7479,(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R (R Z4891 u76 76) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2255,(R Z5658 u100 100),Z2255,Z2255⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,(R Z4351 u91 91),Z7601,Z664⟩,⟨Z1734,(R Z5033 u120 120),Z1734,Z1734⟩,⟨(R u107 Z2432 107),(R Z5835 u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3386,Z7050,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7222,(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4623,Z7809,(R (R Z967 u84 84) u91 91)⟩,⟨Z1959,(R (R Z5433 u91 91) u96 96),Z1959,Z1959⟩,⟨Z2646,(R Z6779 u82 82),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3860,Z7389,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R Z4814 u76 76) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5561,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6861,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z484,(R Z4072 u96 96),(R Z7503 u82 82),Z484⟩,⟨(R u62 Z1515 62),(R (R Z4953 u91 91) u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2299,(R Z5691 u100 100),Z2299,Z2299⟩,⟨Z3107,(R Z6954 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R Z702 u94 94),Z4399,Z7630,(R Z702 u94 94)⟩,⟨Z1771,(R Z5214 u91 91),Z1771,Z1771⟩,⟨(R Z2478 u64 64),Z6269,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,Z7077,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z4675,Z7845,(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z5456 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2667,(R Z6797 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z331 71),Z3882,Z7431,(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4835 u76 76) u96 96) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2173,(R (R (R Z5595 u96 96) u100 100) u120 120),Z2173,Z2173⟩,⟨Z2881,Z6879,Z2881,Z2881⟩⟩,⟨⟨Z553,Z4116,(R Z7541 u82 82),Z553⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z4976 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2345 u125 125),Z5730,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6988,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4443 u96 96),Z7708,(R u71 Z739 71)⟩,⟨Z1826,(R Z5237 u96 96),Z1826,Z1826⟩,⟨Z2498,(R Z6717 u82 82),Z2498,Z2498⟩,⟨Z3501,Z7107,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3757,Z7302,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z4734 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5489 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2683,Z6816,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3990 u76 76) u91 91),Z7455,(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4857 u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 Z2224 107),(R Z5627 u96 96),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z2945 57),Z6897,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,Z4235,Z7583,Z632⟩,⟨(R u65 Z1694 65),(R (R Z4999 u100 100) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2382 126),Z5769,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩,⟨⟨Z779,(R Z4490 u100 100),(R Z7739 u28 28),Z779⟩,⟨Z1871,Z5260,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3572,Z7154,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7165,(R u1 Z6 1)⟩,⟨Z799,(R (R Z4502 u100 100) u120 120),(R Z7747 u28 28),Z799⟩,⟨Z1902,Z5266,Z1902,Z1902⟩,⟨Z2560,Z6742,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,Z7323,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,(R Z4741 u76 76),Z1102,Z1102⟩,⟨Z2038,(R Z5510 u96 96),Z2038,Z2038⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6829 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3998 u76 76) u96 96),Z7460,(R u71 Z368 71)⟩,⟨Z1359,(R (R Z4865 u76 76) u120 120),Z1359,Z1359⟩,⟨(R u107 Z2233 107),(R (R Z5635 u96 96) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2956 121),Z6909,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,(R Z4316 u91 91),(R Z7588 u28 28),Z647⟩,⟨(R u65 Z1703 65),Z5006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),(R Z5780 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z7030,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7199,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4559,Z7789,(R u65 Z854 65)⟩,⟨Z1947,(R (R Z5419 u91 91) u100 100),Z1947,Z1947⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨Z295,Z3827,(R Z7357 u28 28),Z295⟩,⟨(R u7 Z1145 7),(R Z4782 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z5534,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6847 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z436,(R (R Z4039 u76 76) u120 120),Z7485,Z436⟩,⟨Z1485,(R Z4922 u91 91),Z1485,Z1485⟩,⟨Z2260,(R Z5666 u100 100),Z2260,Z2260⟩,⟨(R u121 Z3046 121),Z6930,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R Z4369 u96 96),Z7608,Z679⟩,⟨Z1756,Z5040,Z1756,Z1756⟩,⟨Z2454,(R Z5854 u120 120),Z2454,Z2454⟩,⟨Z3415,Z7059,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R Z7248 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z974 20),Z4643,Z7824,(R u20 Z974 20)⟩,⟨Z1966,(R (R (R Z5440 u91 91) u96 96) u120 120),Z1966,Z1966⟩,⟨Z2655,Z6785,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R Z7400 u82 82),(R u71 Z319 71)⟩,⟨(R u20 Z1183 20),(R Z4820 u76 76),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2136,(R Z5569 u120 120),Z2136,Z2136⟩,⟨Z2825,Z6866,Z2825,Z2825⟩⟩,⟨⟨Z499,Z4091,(R Z7515 u82 82),Z499⟩,⟨(R u63 Z1557 63),(R Z4959 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2319 u61 61),(R (R Z5705 u100 100) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3118 u122 122),Z6971,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4415,Z7657,(R u7 Z710 7)⟩,⟨(R u107 Z1802 107),(R Z5220 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2484,(R Z6493 u28 28),Z2484,Z2484⟩,⟨Z3451,(R Z7084 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3733,Z7275,(R u20 Z158 20)⟩,⟨(R u117 Z1053 117),Z4687,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),(R Z5465 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2672,(R Z6802 u82 82),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z336 7),(R Z3895 u76 76),Z7440,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z4842 u76 76) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u122 122),(R Z5602 u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2897,Z6886,Z2897,Z2897⟩⟩,⟨⟨Z564,(R Z4207 u100 100),(R Z7557 u82 82),Z564⟩,⟨(R Z1630 u64 64),(R Z4984 u96 96),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2354 62),Z5738,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6995 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4459 u96 96) u120 120),Z7715,(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5244 u96 96) u120 120),Z1831,Z1831⟩,⟨Z2503,Z6723,Z2503,Z2503⟩,⟨Z3515,(R Z7132 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z7173,(R u1 Z14 1)⟩,⟨(R Z808 u96 96),Z4515,(R Z7760 u28 28),(R Z808 u96 96)⟩,⟨(R u117 Z1914 117),(R Z5274 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2586,Z6746,Z2586,Z2586⟩⟩,⟨⟨Z268,Z3780,Z7332,Z268⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4748 u76 76) u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2046,(R Z5515 u96 96),Z2046,Z2046⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6833,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4007 u76 76),Z7465,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z4878 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5641 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2963 121),Z6917,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R (R Z4324 u91 91) u100 100),(R Z7592 u28 28),Z652⟩,⟨Z1715,Z5014,Z1715,Z1715⟩,⟨(R u63 Z2404 63),(R Z5820 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7206 u82 82),(R u65 Z31 65)⟩,⟨(R u20 Z880 20),Z4570,Z7799,(R u20 Z880 20)⟩,⟨Z1951,(R Z5424 u91 91),Z1951,Z1951⟩,⟨Z2637,Z6768,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z302 7),Z3831,Z7367,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z4802 u76 76) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5540,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2786 62),Z6852,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z455,Z4055,(R (R Z7491 u28 28) u82 82),Z455⟩,⟨(R (R Z1496 u94 94) u125 125),Z4926,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2267 u43 43),(R Z5680 u100 100),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3092 u64 64),Z6935,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z685,(R Z4376 u100 100),Z7615,Z685⟩,⟨(R Z1760 u100 100),(R Z5048 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2459,Z5957,Z2459,Z2459⟩,⟨Z3427,Z7064,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7255 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),Z4654,Z7830,(R u20 Z982 20)⟩,⟨Z1972,(R (R Z5446 u91 91) u100 100),Z1972,Z1972⟩,⟨Z2660,Z6789,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R Z7413 u28 28),(R u71 Z324 71)⟩,⟨(R u20 Z1195 20),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨(R u63 Z2834 63),Z6870,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z518 u43 43),Z4100,(R Z7520 u82 82),(R Z518 u43 43)⟩,⟨(R u63 Z1571 63),(R Z4967 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2325,Z5712,Z2325,Z2325⟩,⟨(R u62 Z3191 62),Z6978,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4424 u96 96) u100 100),Z7697,(R u7 Z719 7)⟩,⟨Z1819,Z5225,Z1819,Z1819⟩,⟨Z2488,(R Z6533 u28 28),Z2488,Z2488⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3739,Z7285,(R (R Z189 u76 76) u100 100)⟩,⟨(R u117 Z1062 117),(R Z4700 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R (R Z5470 u91 91) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u20 Z2676 20),(R Z6808 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z340 7),Z3955,(R Z7445 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4847 u76 76) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2216 107),(R Z5610 u96 96),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z2904 u64 64),Z6890,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z609,Z4215,(R Z7568 u28 28),Z609⟩,⟨(R u1 Z1663 1),(R Z4989 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),(R Z5750 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3319,Z7006,Z3319,Z3319⟩⟩,⟨⟨Z761,(R Z4470 u100 100),Z7728,Z761⟩,⟨Z1836,(R Z5250 u100 100),Z1836,Z1836⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,⟨Z3525,Z7141,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7189,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4529,Z7772,(R u1 Z817 1)⟩,⟨Z1928,(R Z5289 u120 120),Z1928,Z1928⟩,⟨(R Z2607 u122 122),Z6751,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z285,Z3789,Z7338,Z285⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z4771 u76 76) u96 96),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2053,(R Z5521 u100 100),Z2053,Z2053⟩,⟨(R u117 Z2755 117),Z6837,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4020 u76 76),Z7472,(R u65 Z418 65)⟩,⟨Z1447,(R Z4884 u76 76),Z1447,Z1447⟩,⟨Z2242,(R Z5653 u100 100),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R Z4342 u91 91),(R Z7596 u28 28),Z657⟩,⟨Z1726,Z5029,Z1726,Z1726⟩,⟨(R u107 Z2428 107),Z5826,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3382,Z7046,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z956,Z4582,Z7804,Z956⟩,⟨Z1955,(R Z5429 u91 91),Z1955,Z1955⟩,⟨Z2643,Z6773,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z308 7),Z3854,Z7383,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z4807 u76 76) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z5548 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2792 62),Z6858,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,Z4067,(R Z7497 u82 82),Z473⟩,⟨(R u62 Z1504 62),Z4932,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,(R Z5687 u100 100),Z2280,Z2280⟩,⟨Z3102,Z6942,Z3102,Z3102⟩⟩,⟨⟨Z693,Z4391,Z7625,Z693⟩,⟨(R Z1764 u100 100),(R (R Z5210 u91 91) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2472,Z6145,Z2472,Z2472⟩,⟨Z3437,(R Z7072 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7263,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4666,Z7835,(R (R u20 Z992 20) u28 28)⟩,⟨Z1976,(R (R (R Z5451 u91 91) u100 100) u120 120),Z1976,Z1976⟩,⟨Z2664,(R Z6794 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z328 71),Z3879,Z7419,(R u71 Z328 71)⟩,⟨Z1202,(R (R Z4831 u76 76) u96 96),Z1202,Z1202⟩,⟨Z2162,(R (R Z5591 u96 96) u100 100),Z2162,Z2162⟩,⟨(R u117 Z2863 117),Z6876,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z548,(R Z4110 u120 120),(R Z7534 u82 82),Z548⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z4972,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2339,Z5726,Z2339,Z2339⟩,⟨(R u126 Z3201 126),Z6983,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4432 u96 96),Z7703,(R u7 Z725 7)⟩,⟨Z1823,(R Z5232 u120 120),Z1823,Z1823⟩,⟨Z2493,Z6713,Z2493,Z2493⟩,⟨Z3471,Z7102,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3753,Z7295,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R Z4722 u120 120),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R Z5485 u91 91) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2680,Z6813,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z344 7),(R Z3976 u76 76),(R Z7449 u28 28),(R u7 Z344 7)⟩,⟨(R u90 Z1317 90),(R Z4853 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2221 107),(R Z5615 u96 96),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,Z4227,(R Z7578 u28 28),Z628⟩,⟨(R u1 Z1675 1),(R Z4995 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2368 62),(R Z5765 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3328,Z7016,Z3328,Z3328⟩⟩,⟨⟨Z774,(R Z4482 u100 100),(R Z7736 u28 28),Z774⟩,⟨Z1842,(R (R Z5255 u100 100) u120 120),Z1842,Z1842⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7147,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7194,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z4542 u120 120),Z7778,(R u1 Z828 1)⟩,⟨Z1942,Z5301,Z1942,Z1942⟩,⟨(R (R Z2612 u82 82) u122 122),Z6756,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨Z290,Z3823,Z7342,Z290⟩,⟨(R u7 Z1137 7),(R Z4777 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z5527 u100 100),Z2071,Z2071⟩,⟨(R u117 Z2764 117),(R Z6841 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4027 u76 76),Z7481,(R u65 Z427 65)⟩,⟨(R Z1471 u61 61),(R Z4892 u76 76),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2256,(R (R Z5660 u100 100) u120 120),Z2256,Z2256⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z673,(R Z4352 u91 91),Z7602,Z673⟩,⟨Z1743,Z5034,Z1743,Z1743⟩,⟨(R u107 Z2434 107),(R Z5840 u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3388,Z7051,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7223,(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z4627,Z7810,(R (R Z968 u84 84) u91 91)⟩,⟨Z1961,(R (R Z5435 u91 91) u96 96),Z1961,Z1961⟩,⟨Z2647,Z6780,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z3861,Z7390,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z4815 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5563 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6862,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4074 u100 100),(R Z7510 u82 82),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),(R (R Z4954 u91 91) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2306,(R Z5693 u100 100),Z2306,Z2306⟩,⟨Z3114,(R Z6957 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z703 u94 94),Z4400,Z7631,(R Z703 u94 94)⟩,⟨(R Z1787 u43 43),(R Z5215 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2479 u64 64),Z6273,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,Z7268,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4676,Z7846,Z1023⟩,⟨(R u7 Z1986 7),(R Z5457 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2668,(R Z6798 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),Z3883,(R Z7434 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4836 u76 76) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2175,(R (R Z5596 u96 96) u100 100),Z2175,Z2175⟩,⟨Z2882,Z6880,Z2882,Z2882⟩⟩,⟨⟨Z555,(R Z4195 u91 91),(R Z7547 u82 82),Z555⟩,⟨Z1608,(R (R Z4979 u96 96) u100 100),Z1608,Z1608⟩,⟨(R Z2346 u125 125),Z5732,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u63 Z3231 63),Z6989,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4447 u96 96),Z7709,(R u71 Z740 71)⟩,⟨Z1827,(R Z5239 u96 96),Z1827,Z1827⟩,⟨Z2499,Z6718,Z2499,Z2499⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3758,Z7304,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z4736 u76 76) u91 91),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z5491 u91 91) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u20 Z2684 20),Z6818,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3991 u76 76) u91 91),Z7456,(R u71 Z364 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z4860 u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 Z2226 107),(R (R Z5629 u96 96) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z2946 57),Z6898,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R Z4242 u120 120),Z7584,Z635⟩,⟨(R u65 Z1695 65),(R Z5000 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),(R Z5771 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z7026,Z3339,Z3339⟩⟩,⟨⟨Z780,(R Z4492 u100 100),(R Z7741 u28 28),Z780⟩,⟨Z1893,Z5261,Z1893,Z1893⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7167,(R u1 Z7 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4506 u100 100),(R Z7749 u28 28),(R (R Z805 u76 76) u96 96)⟩,⟨(R u117 Z1903 117),Z5269,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,Z6743,Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3764,Z7325,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z4743 u76 76),Z1105,Z1105⟩,⟨Z2041,(R Z5511 u96 96),Z2041,Z2041⟩,⟨(R (R Z2714 u84 84) u120 120),Z6830,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3999 u76 76) u96 96),Z7461,(R u71 Z369 71)⟩,⟨Z1361,(R Z4866 u76 76),Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R Z5636 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2957 121),Z6911,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z649,(R (R Z4318 u91 91) u96 96),(R Z7589 u28 28),Z649⟩,⟨(R u65 Z1704 65),(R Z5009 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z5781,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z7035,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7200,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4562,Z7791,(R u65 Z856 65)⟩,⟨Z1948,(R Z5420 u91 91),Z1948,Z1948⟩,⟨Z2632,Z6764,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3828,(R Z7359 u28 28),Z296⟩,⟨(R u7 Z1146 7),(R (R Z4799 u76 76) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5535,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6848,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z440,(R Z4042 u76 76),Z7486,Z440⟩,⟨Z1487,Z4923,Z1487,Z1487⟩,⟨Z2261,(R Z5667 u100 100),Z2261,Z2261⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6931,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z680,(R Z4371 u96 96),Z7609,Z680⟩,⟨Z1757,Z5042,Z1757,Z1757⟩,⟨Z2455,Z5855,Z2455,Z2455⟩,⟨Z3422,Z7061,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7252 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z976 20),Z4644,Z7825,(R u20 Z976 20)⟩,⟨Z1968,(R (R Z5441 u91 91) u96 96),Z1968,Z1968⟩,⟨Z2656,Z6786,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R Z7402 u82 82),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R Z4821 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2145,Z5570,Z2145,Z2145⟩,⟨(R u63 Z2830 63),Z6867,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z514,Z4092,(R Z7516 u82 82),Z514⟩,⟨Z1558,(R Z4960 u91 91),Z1558,Z1558⟩,⟨(R Z2320 u61 61),Z5709,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3119 u122 122),Z6973,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4416,(R Z7688 u28 28),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R Z5222 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2485,Z6497,Z2485,Z2485⟩,⟨Z3452,(R Z7086 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3735,Z7276,(R u20 Z161 20)⟩,⟨Z1054,Z4688,Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z5466 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2673 20),(R Z6803 u82 82),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3915 u91 91),Z7442,(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R (R Z4843 u76 76) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2186 u122 122),(R Z5603 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2899 u64 64),(R Z6887 u82 82),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4208 u100 100),(R Z7558 u82 82),(R Z571 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4985 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),(R Z5740 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3302 126),Z7003,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4463 u96 96),Z7723,(R u71 Z749 71)⟩,⟨Z1833,(R Z5245 u96 96),Z1833,Z1833⟩,⟨Z2504,Z6724,Z2504,Z2504⟩,⟨Z3519,(R Z7133 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R Z7178 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4523,(R Z7762 u28 28),(R (R Z809 u76 76) u96 96)⟩,⟨Z1919,Z5285,Z1919,Z1919⟩,⟨Z2587,Z6747,Z2587,Z2587⟩⟩,⟨⟨Z269,Z3782,Z7334,Z269⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4749 u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2047,(R Z5516 u96 96),Z2047,Z2047⟩,⟨(R u117 Z2746 117),Z6834,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4010 u76 76),Z7469,(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R Z4880 u76 76) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2239 107),(R (R Z5644 u96 96) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6919,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z653,(R Z4331 u91 91),(R Z7593 u28 28),Z653⟩,⟨Z1720,Z5015,Z1720,Z1720⟩,⟨(R u63 Z2411 63),Z5821,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7207 u82 82),(R u65 Z32 65)⟩,⟨Z917,Z4571,Z7800,Z917⟩,⟨Z1952,(R Z5425 u91 91),Z1952,Z1952⟩,⟨Z2638,(R Z6769 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z304 7),Z3832,Z7371,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z4803 u76 76) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z5543,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2787 62),Z6854,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z462,Z4056,(R Z7492 u82 82),Z462⟩,⟨(R (R Z1497 u94 94) u125 125),Z4927,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2269 107),(R Z5681 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z687,Z4379,Z7616,Z687⟩,⟨(R Z1761 u100 100),Z5049,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2461,Z6009,Z2461,Z2461⟩,⟨Z3428,Z7069,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7260,(R u65 Z70 65)⟩,⟨(R u20 Z983 20),Z4655,Z7831,(R u20 Z983 20)⟩,⟨Z1973,(R (R Z5447 u91 91) u100 100),Z1973,Z1973⟩,⟨Z2661,Z6790,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z325 71),Z3876,Z7414,(R u71 Z325 71)⟩,⟨Z1197,(R (R Z4827 u76 76) u96 96),Z1197,Z1197⟩,⟨Z2159,(R (R Z5587 u96 96) u100 100),Z2159,Z2159⟩,⟨(R u63 Z2842 63),Z6872,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z519 u43 43),Z4102,(R (R Z7522 u28 28) u82 82),(R Z519 u43 43)⟩,⟨Z1574,Z4968,Z1574,Z1574⟩,⟨Z2332,(R Z5714 u120 120),Z2332,Z2332⟩,⟨(R u62 Z3192 62),Z6979,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4426 u96 96),Z7699,(R u7 Z720 7)⟩,⟨Z1820,Z5227,Z1820,Z1820⟩,⟨Z2489,Z6577,Z2489,Z2489⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3741,Z7288,(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1064 117),Z4702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),(R Z5481 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2677,Z6809,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z341 7),(R Z3963 u120 120),(R Z7446 u28 28),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4849 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2217 107),(R Z5611 u96 96),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2933 57),(R Z6891 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z620,Z4221,Z7569,Z620⟩,⟨(R u1 Z1666 1),(R Z4991 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),Z5761,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3322,Z7007,Z3322,Z3322⟩⟩,⟨⟨Z770,(R Z4471 u100 100),Z7729,Z770⟩,⟨Z1837,(R Z5251 u100 100),Z1837,Z1837⟩,⟨(R u57 Z2509 57),Z6729,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z7143,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7191,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4530,Z7773,(R u1 Z823 1)⟩,⟨Z1931,Z5290,Z1931,Z1931⟩,⟨(R (R Z2608 u82 82) u122 122),Z6753,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨Z287,Z3791,Z7339,Z287⟩,⟨Z1129,(R (R Z4772 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2054,(R Z5524 u100 100),Z2054,Z2054⟩,⟨(R u117 Z2757 117),Z6838,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4022 u76 76),Z7475,(R u65 Z421 65)⟩,⟨Z1461,(R (R Z4886 u76 76) u120 120),Z1461,Z1461⟩,⟨Z2253,(R Z5656 u100 100),Z2253,Z2253⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨Z659,(R Z4343 u91 91),Z7598,Z659⟩,⟨Z1728,Z5030,Z1728,Z1728⟩,⟨Z2429,(R Z5829 u120 120),Z2429,Z2429⟩,⟨Z3384,Z7048,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7218,(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4583,Z7806,(R (R Z964 u84 84) u91 91)⟩,⟨Z1956,(R (R (R Z5431 u91 91) u96 96) u100 100),Z1956,Z1956⟩,⟨Z2644,Z6774,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),Z3858,Z7384,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4810 u76 76) u91 91) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5559,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2795 u53 53),Z6859,(R Z2795 u53 53),(R Z2795 u53 53)⟩⟩,⟨⟨(R u90 Z476 90),Z4068,(R Z7498 u82 82),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R Z4934 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5688 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3104,Z6945,Z3104,Z3104⟩⟩,⟨⟨(R Z699 u94 94),Z4392,Z7627,(R Z699 u94 94)⟩,⟨Z1765,(R Z5211 u91 91),Z1765,Z1765⟩,⟨(R Z2475 u64 64),Z6209,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3439,Z7073,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,Z7265,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),Z4667,Z7843,(R (R u20 Z994 20) u28 28)⟩,⟨Z1977,(R (R Z5452 u91 91) u100 100),Z1977,Z1977⟩,⟨Z2665,(R Z6795 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z3880,Z7420,(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z4832 u76 76) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2166,(R (R Z5592 u96 96) u100 100),Z2166,Z2166⟩,⟨(R u117 Z2864 117),Z6877,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z550,(R Z4111 u120 120),(R Z7537 u82 82),Z550⟩,⟨(R (R Z1603 u96 96) u127 127),Z4973,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2342 u125 125),Z5727,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3202 126),Z6984,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4439 u96 96),Z7705,(R u71 Z733 71)⟩,⟨Z1824,(R (R Z5235 u96 96) u100 100),Z1824,Z1824⟩,⟨Z2495,Z6715,Z2495,Z2495⟩,⟨Z3472,Z7103,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z194,Z3754,(R Z7297 u28 28),Z194⟩,⟨Z1077,(R Z4723 u120 120),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5486 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u20 Z2681 20),Z6814,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3983 u76 76),(R Z7450 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z4854 u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 Z2222 107),(R Z5625 u96 96),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,Z4231,Z7579,Z629⟩,⟨(R u65 Z1689 65),(R Z4996 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),Z5766,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,Z7022,Z3333,Z3333⟩⟩,⟨⟨Z776,(R Z4485 u100 100),(R Z7737 u28 28),Z776⟩,⟨Z1843,(R Z5256 u100 100),Z1843,Z1843⟩,⟨(R u121 Z2541 121),(R Z6734 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7148,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7195,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4543 u120 120),Z7780,(R u65 Z849 65)⟩,⟨Z1943,Z5305,Z1943,Z1943⟩,⟨Z2613,Z6757,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3824,(R Z7343 u28 28),Z291⟩,⟨(R u7 Z1139 7),(R Z4778 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5529 u100 100) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6843 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4030 u76 76),Z7482,(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),(R (R Z4895 u76 76) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2257,(R Z5661 u100 100),Z2257,Z2257⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6927,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z675,(R (R Z4358 u91 91) u120 120),Z7603,Z675⟩,⟨Z1744,Z5036,Z1744,Z1744⟩,⟨(R u107 Z2438 107),Z5841,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3390,Z7055,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7240,(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z4631,Z7812,(R Z969 u91 91)⟩,⟨Z1962,(R (R Z5436 u91 91) u96 96),Z1962,Z1962⟩,⟨Z2648,Z6782,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),Z3862,Z7391,(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z4816 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5564,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z2815 126),Z6863,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4076 u100 100),(R (R Z7512 u28 28) u82 82),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),(R Z4955 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,(R (R Z5695 u100 100) u120 120),Z2310,Z2310⟩,⟨Z3115,(R Z6961 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z704 u94 94),Z4403,Z7634,(R Z704 u94 94)⟩,⟨Z1788,(R Z5216 u91 91),Z1788,Z1788⟩,⟨(R Z2480 u64 64),(R Z6309 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3446,Z7080,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,Z7269,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4681 u120 120),Z7851,Z1044⟩,⟨(R u7 Z1987 7),(R Z5458 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2669,(R Z6799 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z333 71),Z3884,Z7435,(R u71 Z333 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z4838 u76 76) u100 100),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2177,(R Z5598 u96 96),Z2177,Z2177⟩,⟨Z2884,Z6881,Z2884,Z2884⟩⟩,⟨⟨Z557,Z4199,(R Z7548 u82 82),Z557⟩,⟨Z1614,(R Z4980 u96 96),Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z5733,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6990,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4448 u96 96),Z7710,(R u71 Z742 71)⟩,⟨Z1828,(R Z5240 u96 96),Z1828,Z1828⟩,⟨Z2500,Z6719,Z2500,Z2500⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3759,(R (R Z7310 u28 28) u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1098,(R Z4737 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2023 71),(R (R Z5496 u91 91) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u20 Z2685 20),(R Z6819 u28 28),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3994 u76 76),Z7457,(R u71 Z365 71)⟩,⟨Z1352,(R Z4861 u76 76),Z1352,Z1352⟩,⟨(R u107 Z2228 107),(R Z5630 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z2947 57),Z6899,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,(R Z4243 u120 120),Z7585,Z641⟩,⟨(R u65 Z1698 65),Z5002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z7027,Z3341,Z3341⟩⟩,⟨⟨Z782,(R Z4494 u100 100),(R Z7742 u28 28),Z782⟩,⟨(R Z1894 u53 53),Z5262,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2548 121),Z6739,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7156,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38463 ok38463)
