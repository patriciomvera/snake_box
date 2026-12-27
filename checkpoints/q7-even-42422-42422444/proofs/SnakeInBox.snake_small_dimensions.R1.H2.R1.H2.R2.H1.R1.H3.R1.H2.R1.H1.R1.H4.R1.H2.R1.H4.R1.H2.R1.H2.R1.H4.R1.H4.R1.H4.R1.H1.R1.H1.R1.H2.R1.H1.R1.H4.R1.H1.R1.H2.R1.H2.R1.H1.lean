import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s41248 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 999900282413105174) (lf 155653)) (node (lf 1318945) (lf 1117021358502264839) (lf 1318945) (lf 1318945)) (node (lf 1477229061188648968) (lf 1080969471201902650) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13134604253569890156580) (lf 138001863180324) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155211) (lf 3490145) (lf 114361020842020) (lf 1155211)) (node (lf 32438613270563) (lf 9150539909450900865052) (lf 32438613270563) (lf 32438613270563)) (node (lf 1080978823360086160) (lf 8265123235300205346880) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 925805) (lf 1130534363252768862) (lf 925805) (lf 925805))) (node (node (lf 10403111059) (lf 963856091224653852) (lf 101166881488944) (lf 10403111059)) (node (lf 132504104607917) (lf 1117021358502264872) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900403601495457864) (lf 9150639020528540401750) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 974947) (lf 114361558433800) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 119855827861562) (lf 1071978764487606342) (lf 1269787)) (node (lf 3959873583) (lf 1035927976698921014) (lf 3959873583) (lf 3959873583)) (node (lf 6510338135) (lf 1130514566540247052) (lf 6510338135) (lf 6510338135)) (node (lf 974959) (lf 882782497476739084) (lf 974959) (lf 974959)))) (node (node (node (lf 1204359) (lf 3359031) (lf 8781370839695903424538) (lf 1204359)) (node (lf 123705863938193) (lf 8486276978811053899804) (lf 123705863938193) (lf 123705863938193)) (node (lf 8560262142083443753096) (lf 1117009263874179130) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13208400242012121219110) (lf 1130525563401519142) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385041) (lf 3162479) (lf 15570960420) (lf 385041)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8855491103254022799424) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 828743704423596040) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312389) (lf 128651921014824) (lf 8191327243009885143088) (lf 10537312389)) (node (lf 1507506) (lf 1008900880973905964) (lf 1507506) (lf 1507506)) (node (lf 136904298930377) (lf 8634103170363527299168) (lf 136904298930377) (lf 136904298930377)) (node (lf 1126035161941164210) (lf 936859782294880264) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1286173) (lf 954868683179196480) (lf 1286173) (lf 1286173)) (node (lf 140750441808032) (lf 8043681236124437119030) (lf 140750441808032) (lf 140750441808032)) (node (lf 1008928926440472734) (lf 1130525562193559572) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 828753601639006240) (lf 4630618117)) (node (lf 12013854883) (lf 900805692213379100) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173196812426) (lf 1053967664244621370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915977) (lf 138002669371440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 3473785) (lf 909828290939273254) (lf 1433759)) (node (lf 3288719399) (lf 123151745237032) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 9150593976835685220424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913796782) (lf 8191029983444245594120) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 1116987274916986924) (lf 118761215950936) (lf 12282224791)) (node (lf 1107986675685277862) (lf 8265042159511796252716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 138002266234954) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 5682272791614206427148) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 1008916276754251848) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 8412679167994082541622) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 137999044345882) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 7969759133148945661972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3359063) (lf 114359947280416) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 8486367050803601473564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448523) (lf 9150485886046581620800) (lf 14027448523) (lf 14027448523)) (node (lf 58830516477995) (lf 138003608223814) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 3473791) (lf 127557308825638) (lf 11879456905)) (node (lf 1450033) (lf 1008922871206674472) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 9150593983432754987092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363505) (lf 7231871349203642138632) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805747849) (lf 1035927978913873974) (lf 127557309071428) (lf 10805747849)) (node (lf 4094124059) (lf 9150593961442522431532) (lf 4094124059) (lf 4094124059)) (node (lf 794717) (lf 138002669043720) (lf 794717) (lf 794717)) (node (lf 1153058410315055288) (lf 7969714092754625363980) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 8855464076158700388406) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181475939) (lf 1130496975696117792) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 8191327227616722354196) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 114359276191766) (lf 286731)) (node (lf 10625756950164884652048) (lf 864776894657396764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107668906181) (lf 981894675969933370) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062977070778040516) (lf 138003608223780) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155085) (lf 3424613) (lf 12348604452) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8486484144393913319452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 892973) (lf 5903588682303826657288) (lf 892973) (lf 892973))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 127555698294832) (lf 14161240211)) (node (lf 1080969475564880044) (lf 7822239236948668891180) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384981) (lf 8634085152666482901082) (lf 14564384981) (lf 14564384981)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 125351036928007) (lf 999917878491463768) (lf 85231410240267290920763402)) (node (lf 11732417493144888000542) (lf 7379562420672666271798) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 105784551419033653416149022) (lf 1130534357749841932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249018097) (lf 972854491232124940) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3522875) (lf 7453250302382673575962) (lf 1335435)) (node (lf 15101075617) (lf 819740897981153308) (lf 15101075617) (lf 15101075617)) (node (lf 6107521091) (lf 1117010363385823290) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 138001058709546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 6494019617145101828134) (lf 81605370723245044590002182)) (node (lf 59926672416805) (lf 1080958476085461032) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 8043735289215570313288) (lf 48933972254741) (lf 48933972254741)) (node (lf 61030076833871) (lf 7969660047360073564168) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408773) (lf 136347495235595) (lf 107764488126532) (lf 14295408773)) (node (lf 1507476) (lf 1080958476085575724) (lf 1507476) (lf 1507476)) (node (lf 9150593986187843240136) (lf 8855491123045232099428) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 991351) (lf 1071971069651173384) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 963875882702389312) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8855337975369133785142) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348696) (lf 137998775910422) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 720657306655916052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 828759099197227040) (lf 9463472261)) (node (lf 1017911383730471075) (lf 1008892084880883740) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 7315431437) (lf 1080990361923141690) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803273) (lf 1130534360165761072) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3219847) (lf 127555698212902) (lf 1187857)) (node (lf 385067) (lf 136347495383080) (lf 385067) (lf 385067)) (node (lf 52232775721031) (lf 8043744303011894837332) (lf 52232775721031) (lf 52232775721031)) (node (lf 1076488969238724782) (lf 936833394015420424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782145171) (lf 864791188308672523) (lf 999917876880851032) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 8265096202707324796972) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 1130480481410842632) (lf 120410684874907) (lf 120410684874907)) (node (lf 1117028512710705334) (lf 693631310845132812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 963886877550231636) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571876035) (lf 8265123229802647207990) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441489) (lf 138001058578458) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293455) (lf 101165002440724) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 972891879459455008) (lf 40134926016521)) (node (lf 819750800901554310) (lf 7822320292945868685340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 8412670166292385923136) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 1130522267282505802) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 100064886702087) (lf 1044957170481479718) (lf 14027202705)) (node (lf 35737416605713) (lf 981902372551442472) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 9150639019429028773972) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 1044926382142177288) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563844233) (lf 1116992772206690358) (lf 114362765885510) (lf 14563844233)) (node (lf 11584825526706189451290) (lf 8634112148975479734316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761885) (lf 1130534357481406472) (lf 761885) (lf 761885)) (node (lf 2056411) (lf 7231871351402665394188) (lf 2056411) (lf 2056411))) (node (node (lf 253979) (lf 1117012563684425818) (lf 253979) (lf 253979)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 137999447277600) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 101165136379926) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548899) (lf 3326251) (lf 127557308694550) (lf 548899)) (node (lf 106113677910173) (lf 1080949679992406044) (lf 106113677910173) (lf 106113677910173)) (node (lf 119311039013001) (lf 1080973869248479290) (lf 119311039013001) (lf 119311039013001)) (node (lf 129757943210180) (lf 1130500274633703462) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 95118293049477) (lf 3424615) (lf 130854232637476) (lf 95118293049477)) (node (lf 783720904639398026) (lf 8486511165991677591580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 8634085138372831739968) (lf 14430150867) (lf 14430150867)) (node (lf 16175177957) (lf 936825697433911304) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243008891726479364) (lf 3892641799) (lf 7969876242132420296752) (lf 1243008891726479364)) (node (lf 1080969475564863632) (lf 8633895976193365557292) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762043081) (lf 8634103167064992415834) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 128652189450298) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477601) (lf 8265006136212335362102) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162959) (lf 137998641692692) (lf 123710025162959) (lf 123710025162959)) (node (lf 17248952513) (lf 8191327223218675843084) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597603) (lf 3350935) (lf 127555698114586) (lf 1597603)) (node (lf 2617548835) (lf 7896026204447548293148) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1053962166686400570) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108013067185963174) (lf 1130522265135022122) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1433745) (lf 3359091) (lf 792724798580326438) (lf 1433745)) (node (lf 130304007577741) (lf 963870381587218472) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 8855392028460266979400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110620845065368920025317422) (lf 5682272789415183171592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295474325) (lf 94567328596012) (lf 127556503666756) (lf 14295474325)) (node (lf 30239992635415) (lf 7896071249239915102252) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 9150666050922397696102) (lf 52232909905995) (lf 52232909905995)) (node (lf 974951) (lf 1044957168468213768) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 1035933476472012864) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401323098144) (lf 137998776188950) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260681) (lf 936836693355659284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 882806692772347936) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 1080949679992553500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495254456089477132) (lf 1117024657037197370) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1117024664621449416) (lf 138004682702958) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 2214731785) (lf 3441021) (lf 8191237165519779430438) (lf 2214731785)) (node (lf 909359) (lf 1008911876090232872) (lf 909359) (lf 909359)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662171696) (lf 936836692550352904) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12416376981) (lf 954863185621057590) (lf 1071978769453793374) (lf 12416376981)) (node (lf 12953526455) (lf 8412679162496524402732) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 1130491476527284232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1693419988264583256) (lf 693631313126834188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572181645) (lf 1035944471588290644) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 8855419040162426601526) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191888) (lf 138002669191194) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227925) (lf 936856484565254164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 91264163037220) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 9150485866255372320796) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178595529) (lf 9150539929242110165056) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224435015574619766954) (lf 138003206504536) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812111379) (lf 126452897726475) (lf 1044931881982099498) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1008926169741606952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 8855419057754612645974) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419117745) (lf 828759097586614280) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139169) (lf 105557411708939) (lf 1071967769371164742) (lf 14564139169)) (node (lf 4362575917) (lf 9150666019036560490540) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1130491476795719692) (lf 15101305045) (lf 15101305045)) (node (lf 1711431637323710524) (lf 1044928581433901068) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 778271) (lf 1053965467436007520) (lf 778271) (lf 778271)) (node (lf 98531217821735768159698950) (lf 900825483422728250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 1130525562998865952) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 747680006213517334) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 6125039693076896153626) (lf 1204357)) (node (lf 123708011454623) (lf 7084324429206577840156) (lf 123708011454623) (lf 123708011454623)) (node (lf 972891882211803272) (lf 1008922871206674490) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 65428391780391) (lf 137999849930790) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 774704907479523466) (lf 3441003) (lf 13959217188) (lf 774704907479523466)) (node (lf 1053937981793255562) (lf 8634103132980131954716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698602707) (lf 8855464081656258527296) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929895) (lf 5682263782215928414216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 117656804573224) (lf 999895880608301104) (lf 14295408787)) (node (lf 1466531) (lf 900814488306401324) (lf 1466531) (lf 1466531)) (node (lf 15101272277) (lf 9150621008329054142554) (lf 15101272277) (lf 15101272277)) (node (lf 2056371) (lf 972852292208869384) (lf 2056371) (lf 2056371))) (node (node (lf 8043492070650799079562) (lf 900825483422728199) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 8855301946572114755638) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708973774) (lf 1130511268542185492) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3187075) (lf 7231799298206673846292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7969903251635556663322) (lf 2483101701)) (node (lf 6644097059) (lf 8486322014807327686684) (lf 6644097059) (lf 6644097059)) (node (lf 129207314768067) (lf 1035951066443415610) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835916005) (lf 138001058758704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 3375481) (lf 1044931881713664038) (lf 1695883)) (node (lf 129753983303820) (lf 1080963973643681832) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311307415701) (lf 8634040106774604464200) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058063) (lf 675614715594063880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044682629126) (lf 900814492534374444) (lf 122058139484230) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 8486367059599694495788) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 137999447662624) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 1116998270033264704) (lf 33537050976269) (lf 33537050976269)) (node (lf 1017928978064244931) (lf 8855392018564662329398) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141302345490649) (lf 1130525562327777302) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3391829) (lf 1071957877122252832) (lf 73735)) (node (lf 56628540153895) (lf 7896071240443822080028) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 8265042170506912530496) (lf 7449731147) (lf 7449731147)) (node (lf 59930564976683) (lf 1130534361507938372) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715085) (lf 3359103) (lf 999890383050162214) (lf 10805715085)) (node (lf 11745452199) (lf 954873077803057192) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 8412724220483030745172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192107241) (lf 114358336389128) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563942551) (lf 981884783653765174) (lf 127556502732868) (lf 14563942551)) (node (lf 16711688377) (lf 9150566939844758159404) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1130500272620437512) (lf 6241869909) (lf 6241869909)) (node (lf 141303956185273) (lf 6125039685380314759180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990878240020267148) (lf 1008923973335646294) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 8634085132875273601078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397715736690848) (lf 138004279803930) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227927) (lf 114359141974036) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3342687) (lf 127554757672996) (lf 106507)) (node (lf 1333091880732491784) (lf 8412670146501176623132) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 132505178546321) (lf 8486466149786613104704) (lf 132505178546321) (lf 132505178546321)) (node (lf 7315742821) (lf 1130525566756962392) (lf 7315742821) (lf 7315742821))) (node (node (lf 10134659219) (lf 864776899690758172) (lf 909820588183830570) (lf 10134659219)) (node (lf 106114751783085) (lf 1117012562409111592) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445818464107209818288) (lf 7969786148149640167432) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878685320429716) (lf 116557292929082) (lf 130855843250246) (lf 972878685320429716)) (node (lf 532539) (lf 963870381587251254) (lf 532539) (lf 532539)) (node (lf 1826911) (lf 792710508083281932) (lf 1826911) (lf 1826911)) (node (lf 2105581) (lf 1044931879968833548) (lf 2105581) (lf 2105581))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 1008911876090232890) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442787) (lf 137999849668644) (lf 15772442787) (lf 15772442787)) (node (lf 3309861) (lf 8781442895090918227990) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 936856484699471894) (lf 286725)) (node (lf 35736342732817) (lf 1117021359777448042) (lf 35736342732817) (lf 35736342732817)) (node (lf 119311039013061) (lf 1116998268757737530) (lf 119311039013061) (lf 119311039013061)) (node (lf 13134604257418382180388) (lf 16844898340) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1269899) (lf 3514795) (lf 972874282441244708) (lf 1269899)) (node (lf 58827831877675) (lf 8265105201110486532124) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670224) (lf 8412697187890150195264) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194605) (lf 138004683096174) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 1008892087498440732) (lf 114361558761520) (lf 12013723795)) (node (lf 132503030833297) (lf 1117024657037197352) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498056) (lf 9150666042126304673878) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 974931) (lf 972878683709308936) (lf 974931) (lf 974931))) (node (node (lf 50029725442067) (lf 119856096297018) (lf 130857453862982) (lf 50029725442067)) (node (lf 483383) (lf 1053942375476838454) (lf 483383) (lf 483383)) (node (lf 53332690001951) (lf 138002669076492) (lf 53332690001951) (lf 53332690001951)) (node (lf 974943) (lf 936856484028383244) (lf 974943) (lf 974943)))) (node (node (node (lf 1335431) (lf 3391803) (lf 84667093254170) (lf 1335431)) (node (lf 123708011454621) (lf 8633850931400998748188) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 13208400238163494748198) (lf 138004279902246) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647185) (lf 3211631) (lf 999917870841004068) (lf 647185)) (node (lf 33538124898317) (lf 981879282806915112) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 9150639008433912496192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 7231790284410349322248) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1286293) (lf 128652189450280) (lf 1044953872617635888) (lf 1286293)) (node (lf 12349489300) (lf 1026915279751823404) (lf 12349489300) (lf 12349489300)) (node (lf 15101272265) (lf 9150612004428334268512) (lf 15101272265) (lf 15101272265)) (node (lf 991349) (lf 972891877848842248) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 954868679756480523) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 8265042165009354391606) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1004422578034032798) (lf 1130534358286712852) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293443) (lf 693635711173345300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7231871362397781671968) (lf 2483200005)) (node (lf 15235080355) (lf 954848888547131420) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1080989262411497530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 1130522265537675312) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695903) (lf 3506553) (lf 114361558679590) (lf 1695903)) (node (lf 401455) (lf 125351036928040) (lf 401455) (lf 401455)) (node (lf 990909030104334484) (lf 8855464086054305038408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8855513644349823500462) (lf 1044917586049024008) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 100064618299446) (lf 122059750834270) (lf 14429708439)) (node (lf 1107986675685277846) (lf 8412616112101741101100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610245066955) (lf 16846028917) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577781975) (lf 828744804203675660) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397517) (lf 1026930675263766600) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778691653) (lf 8486466144289054965814) (lf 6778691653) (lf 6778691653)) (node (lf 123709890961617) (lf 1130494776270176282) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 828759098391920660) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3178841) (lf 999887084515278880) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8633941003393546321948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989007) (lf 7896161332227578953792) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164705535475786) (lf 16846225478) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14026940553) (lf 3506559) (lf 1071971071664439334) (lf 14026940553)) (node (lf 35737416622121) (lf 1026937269984591912) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108004270019068054) (lf 8634103163766457532500) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132507191877809) (lf 747672309632122888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458901) (lf 1035927979182309430) (lf 8191327254005001420868) (lf 12416458901)) (node (lf 3959840811) (lf 8634103141776224976940) (lf 3959840811) (lf 3959840811)) (node (lf 6510321693) (lf 1130522262853320712) (lf 6510321693) (lf 6510321693)) (node (lf 1121531562716496056) (lf 114358604824588) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270367) (lf 1008926172627337306) (lf 270367) (lf 270367)) (node (lf 56629748359235) (lf 9150611981338590085174) (lf 56629748359235) (lf 56629748359235)) (node (lf 6778806339) (lf 1130500274231050272) (lf 6778806339) (lf 6778806339)) (node (lf 3195163) (lf 1044953870738587668) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 999881586957139990) (lf 548875)) (node (lf 87046201075363972919820304) (lf 954848888546983964) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502109321) (lf 1008916274136809530) (lf 119310502109321) (lf 119310502109321)) (node (lf 129757943210210) (lf 16846225444) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 3020136461) (lf 3457381) (lf 13960151076) (lf 3020136461)) (node (lf 90068884532267569981440010) (lf 8634058096983858167836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 9150566950839874437184) (lf 5839167571) (lf 5839167571)) (node (lf 16175177963) (lf 828739306377019400) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220629) (lf 1116978478823964700) (lf 1071957878195994672) (lf 1220629)) (node (lf 1080961229026328720) (lf 8043600165833586163756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509769) (lf 8855446081551400173658) (lf 123709622509769) (lf 123709622509769)) (node (lf 13651122103079349665842) (lf 882780298453483528) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590831888008332066826) (lf 125353654517818) (lf 127557846040664) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 1130485979774369812) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249018081) (lf 127552744636428) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3211583) (lf 792718201510559770) (lf 1597579)) (node (lf 123708011454609) (lf 7084369465202851627036) (lf 123708011454609) (lf 123708011454609)) (node (lf 7181262915) (lf 1008926169741606970) (lf 7181262915) (lf 7181262915)) (node (lf 1108016365787996386) (lf 138000118366250) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1187979) (lf 3441009) (lf 828755801064947750) (lf 1187979)) (node (lf 33538393350157) (lf 1116987273641295912) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400632900) (lf 8265096218100487585864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 61030076833839) (lf 8191020976244990836744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1745045) (lf 136348770959400) (lf 114362364133444) (lf 1745045)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 9150639028225121796196) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025429) (lf 981890281211904064) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 1130494776001740822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 7231916398394055458848) (lf 10000343173)) (node (lf 55528357437477) (lf 1026906483658801180) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495254456089526340) (lf 1117019159478976570) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1117024664621465828) (lf 138002266783818) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957193) (lf 3375485) (lf 1071957877524906022) (lf 1140957193)) (node (lf 7449468971) (lf 954868679756480552) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 8265105231896812109908) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 7969687068957837836296) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 864791193341919286) (lf 127557845844056) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 8412670155297269645356) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1130484879457419272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 981901276059746388) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 1130511268944838682) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 114361558532116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 1044953871543894048) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8486457142587358347328) (lf 16040845519) (lf 16040845519)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7674638256168252833928) (lf 9328607239) (lf 1071984265803972646) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1008923970718318632) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 9150666041026793046100) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419314385) (lf 765686708141637640) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139157) (lf 1116992772475125814) (lf 972888576092618822) (lf 14564139157)) (node (lf 4362575931) (lf 9150620983040286703660) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 893021) (lf 936839991353720844) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 1026943869403299936) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 8855491097756464660534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 1130514567882424352) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 82468069998614) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1044953870872805398) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 1116978477548240924) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035209) (lf 1117002666804314170) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 101166210785318) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 114362363183140) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8634085118581622439964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 8855446067257749012544) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 7969624018563054534664) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981046450943836164) (lf 9328607272) (lf 909823886718713904) (lf 10182981046450943836164)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 9150612001129799385178) (lf 14564384969) (lf 14564384969)) (node (lf 2023603) (lf 1044942874816839688) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 131950724382778) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187618913386528) (lf 8412580088802280210486) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025162911) (lf 1130494775867523092) (lf 123710025162911) (lf 123710025162911)) (node (lf 17248821441) (lf 1044953870201716748) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 1071957876719599642) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1080983764853276730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365787996326) (lf 1130525563669954602) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1695889) (lf 3391859) (lf 7453277330577507614758) (lf 1695889)) (node (lf 96768634470540) (lf 981884780365135912) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295408773) (lf 864785690750451719) (lf 1071964475802632260) (lf 14295408773)) (node (lf 3691307031) (lf 8043645201829859950636) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 974935) (lf 1071984263790706696) (lf 974935) (lf 974935))) (node (node (lf 33537319477269) (lf 1053947873035026439) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212121) (lf 1130514567211335702) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 7969714097152671875092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 101165807747104) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1116978477548388380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1130514570298343492) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 3473789) (lf 909818389160575014) (lf 3288473609)) (node (lf 11879702699) (lf 1053947873035026472) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 9150548947436481200212) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792662171696) (lf 1044923083607244808) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14563860629) (lf 954863185889493046) (lf 130857454469230) (lf 14563860629)) (node (lf 136902151184567) (lf 8265123224305089069100) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 137997836386312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 206716307144792) (lf 7969687071156861091852) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 720662262378037388) (lf 1053958870366240852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182341) (lf 9150566945342316298294) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 1130522264061280282) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293461) (lf 7969876226739257507860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13490004101) (lf 3211615) (lf 114360349671460) (lf 13490004101)) (node (lf 22542605918217) (lf 7896161312436369653788) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 8043744292016778559552) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444022773874507946) (lf 138003609157726) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812127763) (lf 85770966990876) (lf 882806693443436586) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1026940568519524392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 9150566962934502342742) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818464107210014928) (lf 7231916385199915925512) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14564139145) (lf 105562444922938) (lf 118761215164486) (lf 14564139145)) (node (lf 4362575901) (lf 864791188308705334) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 137998104821772) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 828759097855049740) (lf 2105595) (lf 2105595))) (node (node (lf 10805829787) (lf 1080987064931844192) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 138004279853088) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 936839992024809494) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 828750302701420570) (lf 1335429)) (node (lf 10805813393) (lf 7379472334386467536924) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249731208) (lf 1026937269984591930) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774704907278172292) (lf 3457387) (lf 122052099489828) (lf 774704907278172292)) (node (lf 1417261) (lf 8855464061865049227292) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 9150611986836148224064) (lf 14430134467) (lf 14430134467)) (node (lf 7584211051) (lf 5903624711100845686792) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312403) (lf 119855827861544) (lf 127555160555568) (lf 10537312403)) (node (lf 1466515) (lf 954857684640153644) (lf 1466515) (lf 1466515)) (node (lf 136903762026697) (lf 8855491117547673960538) (lf 136903762026697) (lf 136903762026697)) (node (lf 1859795) (lf 999873890375745544) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615114) (lf 900825487650652224) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115221553312) (lf 9150449851752004452406) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265145767599913156766) (lf 137998641971220) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195139) (lf 936831195797438484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 972891879056801818) (lf 4630585349)) (node (lf 3422904355) (lf 8633895967397272535068) (lf 3422904355) (lf 3422904355)) (node (lf 981897982089117834) (lf 1053965465221333050) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608659657) (lf 138000521019440) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302663) (lf 3408249) (lf 8781442903887011250214) (lf 1302663)) (node (lf 129754184654988) (lf 1116992771199516712) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510330671253) (lf 9150548940839411433544) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994831) (lf 7453160220494521352200) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777044239291965446) (lf 1008900883591462956) (lf 15570763846) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 8633941012189639344172) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955624935450) (lf 16845283364) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 954873081225707592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 138004279771158) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 747678906701889556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3424597) (lf 936856485370560544) (lf 188423)) (node (lf 56628003266595) (lf 8043645193033766928412) (lf 56628003266595) (lf 56628003266595)) (node (lf 6375989319) (lf 8412616123096857378880) (lf 6375989319) (lf 6375989319)) (node (lf 61030076801099) (lf 138002265882694) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 3383707) (lf 127554489466918) (lf 11879456909)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881943) (lf 8486511196778003169364) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419363561) (lf 972852292208590856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416376969) (lf 1008906381149601846) (lf 936859786321412164) (lf 12416376969)) (node (lf 2039993) (lf 8486511174787770613804) (lf 2039993) (lf 2039993)) (node (lf 761947) (lf 138001058430984) (lf 761947) (lf 761947)) (node (lf 136904835801273) (lf 828750301761896460) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990879889489035404) (lf 1035945571099918422) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670170696942895236) (lf 8855446061760190873654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746396616225063072) (lf 1130534358689366042) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277079) (lf 999880487445512212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3375457) (lf 1071950177184858148) (lf 221195)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 8634040102376557953088) (lf 132506252353681) (lf 132506252353681)) (node (lf 893035) (lf 138004280311896) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 900805696441352220) (lf 1071950177185087530) (lf 10403094675)) (node (lf 132503030849709) (lf 1080987063388209192) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865737) (lf 9150593984532266614870) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445818464106941382832) (lf 1044931879700398088) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878684649324680) (lf 116557561364538) (lf 999917870841004102) (lf 972878684649324680)) (node (lf 4362526767) (lf 981884780365168694) (lf 4362526767) (lf 4362526767)) (node (lf 53332690034775) (lf 1130500272888872972) (lf 53332690034775) (lf 53332690034775)) (node (lf 2105565) (lf 114361558466572) (lf 2105565) (lf 2105565))) (node (node (lf 14966579355) (lf 1053968765970890854) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 1026926274868150330) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 138000118136868) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 882806692101259286) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 7969876227838769135638) (lf 548869)) (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035269) (lf 954873077803057210) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425541) (lf 138002265882660) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1400971) (lf 3375461) (lf 127555160375332) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150548916650155622428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906933904) (lf 8486484164185122619456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 893029) (lf 5460866824533992112136) (lf 893029) (lf 893029))) (node (node (lf 14161207443) (lf 1008892087766876188) (lf 972878686393663536) (lf 14161207443)) (node (lf 132504104607889) (lf 819749694074175532) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 8412724223781565628506) (lf 123709622509781) (lf 123709622509781)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 123154362794042) (lf 999913480042299466) (lf 50031738724379)) (node (lf 483375) (lf 1080963973643714614) (lf 483375) (lf 483375)) (node (lf 6376087639) (lf 1130525561656688652) (lf 6376087639) (lf 6376087639)) (node (lf 909407) (lf 1044942875085275148) (lf 909407) (lf 909407)))) (node (node (node (lf 1597575) (lf 3473723) (lf 828753601236353050) (lf 1597575)) (node (lf 12953329809) (lf 8855211860285916020764) (lf 12953329809) (lf 12953329809)) (node (lf 6107553867) (lf 1008923970718318650) (lf 6107553867) (lf 6107553867)) (node (lf 128108608643239) (lf 1130534359494672422) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 3285391) (lf 1071975465952673828) (lf 385055)) (node (lf 59926403964941) (lf 1008900880973791272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 9150666030031676768320) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 666607516339306504) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295474325) (lf 131950455947304) (lf 8781623053369664536624) (lf 14295474325)) (node (lf 12349489300) (lf 1035922479140782124) (lf 12349489300) (lf 12349489300)) (node (lf 16711950553) (lf 9150639026026098540640) (lf 16711950553) (lf 16711950553)) (node (lf 958565) (lf 999913475613114376) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 954868683447631936) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8412616117599299239990) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 747685503771656224) (lf 4630683653)) (node (lf 12013887651) (lf 963856087936090140) (lf 12013887651) (lf 12013887651)) (node (lf 5033730061) (lf 1117018059967332410) (lf 5033730061) (lf 5033730061)) (node (lf 132506789388489) (lf 1130525564072607792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1695919) (lf 3539321) (lf 972878685722574886) (lf 1695919)) (node (lf 7449485359) (lf 128649974464552) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573102740) (lf 9150620998433449492552) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317913600174) (lf 5903651732698609958920) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429905047) (lf 100064886734902) (lf 15570960568) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 8633977040986658373676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 138003608412254) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781943) (lf 675616914617319436) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682651) (lf 1035937874518523976) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681115941660810297348) (lf 8634040096878999814198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1130496975293464602) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 7231916391796985692180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3227993) (lf 127554086813728) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8855301932278463594524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 8043735284817523802176) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164705535475754) (lf 138004682096710) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879587985) (lf 85770966892555) (lf 8191327237512327004198) (lf 11879587985)) (node (lf 35737416605737) (lf 1080980466318344232) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101206) (lf 9150611997831264501844) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507057856721) (lf 936839991085285384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942549) (lf 1053942377691824182) (lf 1044953873959813188) (lf 14563942549)) (node (lf 3959840795) (lf 8855464070661142249516) (lf 3959840795) (lf 3959840795)) (node (lf 761941) (lf 1130525561388253192) (lf 761941) (lf 761941)) (node (lf 1153058409375531192) (lf 127552744357900) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375612447) (lf 1035947770123173978) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 8634112154473037873206) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806307) (lf 138001058627616) (lf 6778806307) (lf 6778806307)) (node (lf 3244315) (lf 720658408449245206) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 127553415725078) (lf 286739)) (node (lf 10625756967207516225552) (lf 981870486713860124) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595131529) (lf 1026930672914726970) (lf 128106595131529) (lf 128106595131529)) (node (lf 127558718603460) (lf 138004682096676) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 122058139484196) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 9150566931048665137180) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 8412724209487914467392) (lf 6107603027) (lf 6107603027)) (node (lf 15906726117) (lf 630578719320277000) (lf 15906726117) (lf 15906726117))) (node (node (lf 46731190509587) (lf 100064618266664) (lf 882802288686039088) (lf 46731190509587)) (node (lf 8855301943827497320592) (lf 8264961094718503436332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930391) (lf 9150593986731289870426) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 936856483759947784) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 126453166161978) (lf 1071975472529522776) (lf 85232590957989897477251082)) (node (lf 4362575921) (lf 7896071254737473241142) (lf 4362575921) (lf 4362575921)) (node (lf 123710025195727) (lf 1130488178797658132) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249018049) (lf 1044946173620207628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3244351) (lf 114361558581274) (lf 1335443)) (node (lf 8265006124671624773776) (lf 7379517370382741323804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7181393995) (lf 1026940568519524410) (lf 7181393995) (lf 7181393995)) (node (lf 9076870068535266394278) (lf 1130514568553513002) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 3457393) (lf 8781415882289246978086) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 100059450884136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 8412670170690432434248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960527) (lf 1044916486537379848) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312389) (lf 819749699509993516) (lf 972885284000301124) (lf 10537312389)) (node (lf 3691405351) (lf 7379562415175108132908) (lf 3691405351) (lf 3691405351)) (node (lf 52233044189259) (lf 9150666049822886068324) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147479) (lf 1044953869933281288) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 1008911878707740736) (lf 33537051025421) (lf 33537051025421)) (node (lf 5570617411) (lf 7896161326730020814902) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348640) (lf 1130496975025029142) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211529) (lf 828750302298767380) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 792721500045443104) (lf 13221568645)) (node (lf 55528088969221) (lf 1035913683047759900) (lf 55528088969221) (lf 55528088969221)) (node (lf 1495254456089526284) (lf 1080992560946430010) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1080992019110461640) (lf 16846028984) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214731789) (lf 3391869) (lf 936856485773213734) (lf 2214731789)) (node (lf 385063) (lf 963875879145439272) (lf 385063) (lf 385063)) (node (lf 48934106488855) (lf 8412679184486756958292) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946225) (lf 828750301493461000) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805764245) (lf 900819990092513334) (lf 1071975470918910040) (lf 10805764245)) (node (lf 1515703) (lf 8634031084182186917932) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675162) (lf 1130485978969063432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682645) (lf 1008922873824018516) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 8486484158687564480566) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441441) (lf 137999044624410) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178773) (lf 972878684514615316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 792724797103849508) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 8265042150715703230492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978771065200842) (lf 8634031095177303195712) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9224444023324234498218) (lf 138004280197194) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 105562176487435) (lf 828759099868315690) (lf 1204243)) (node (lf 35737416572945) (lf 1080981565829988392) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106603593) (lf 8412697199984778100822) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419314353) (lf 936842190108573704) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416458889) (lf 105557411708935) (lf 999910174259494982) (lf 12416458889)) (node (lf 4094124077) (lf 8855491092258906521644) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 1130485979237498892) (lf 14832853205) (lf 14832853205)) (node (lf 892989) (lf 7453250294686092181516) (lf 892989) (lf 892989))) (node (node (lf 253975) (lf 1035951068658057312) (lf 253975) (lf 253975)) (node (lf 98531217821732469624815622) (lf 9150639002936354357302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789635) (lf 138002669240352) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 114359275913238) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1071984264730230806) (lf 1106053)) (node (lf 12953329823) (lf 6715389547731715719196) (lf 12953329823) (lf 12953329823)) (node (lf 128107668906121) (lf 963886874261880890) (lf 128107668906121) (lf 128107668906121)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 702640716170477700) (lf 3359083) (lf 972885277557686308) (lf 702640716170477700)) (node (lf 1053937981860438154) (lf 8855446047466539712540) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916739) (lf 9150593972437638709312) (lf 14295916739) (lf 14295916739)) (node (lf 15906676909) (lf 1044912088490803208) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678052057092) (lf 109960223064104) (lf 114361021022256) (lf 1243039678052057092)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 8634112174264247173210) (lf 16711885015) (lf 16711885015)) (node (lf 2056419) (lf 909801896486158344) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 136348502523962) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 8486367065097252634678) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099727) (lf 1130496974890811412) (lf 122610245099727) (lf 122610245099727)) (node (lf 1157561459784024256) (lf 8781623033578455236620) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 872488965) (lf 3522881) (lf 936856484967907354) (lf 872488965)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 1117012562409111610) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108016365720846502) (lf 138004279935018) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 3424627) (lf 936845490656772134) (lf 1302667)) (node (lf 129754184655018) (lf 1026920777309929512) (lf 129754184655018) (lf 129754184655018)) (node (lf 121510599237829) (lf 8265105225299742343240) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090831) (lf 828744803935240200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 864785690750451723) (lf 13960151110) (lf 1237015)) (node (lf 7986405399) (lf 8265006130714777223212) (lf 7986405399) (lf 7986405399)) (node (lf 50033349713947) (lf 137997837049864) (lf 50033349713947) (lf 50033349713947)) (node (lf 974903) (lf 666609713080860684) (lf 974903) (lf 974903))) (node (node (lf 33537319477261) (lf 1053947873035026443) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 138002669158422) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326217) (lf 114359141695508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 882786900221427845) (lf 3490125) (lf 114361558630432) (lf 882786900221427845)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 7896107289032050409536) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084363) (lf 1130522266879852612) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288604689) (lf 3506557) (lf 114360349933606) (lf 3288604689)) (node (lf 11879702695) (lf 1080969471201902632) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 8265123246295321624660) (lf 65426780905495) (lf 65426780905495)) (node (lf 202317723713584) (lf 101164196855816) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805764233) (lf 963870384875814966) (lf 114362363199556) (lf 10805764233)) (node (lf 16711622839) (lf 8634058105779951190060) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1130494775062216712) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 8781343810401557757964) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990879889489084564) (lf 1117009264881107028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026937276696404162) (lf 8412724203990356328502) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9445746397716005191840) (lf 999883787524096026) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162391) (lf 8191237155624174780436) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900799099506311300) (lf 3277151) (lf 972868784883023908) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8043735265026314502172) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353737) (lf 8265105220901695832128) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 16846225616) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 819740903416971292) (lf 972878685991010346) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1035947767908483112) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 8486511197877514797142) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445818464107210014896) (lf 792708305905909768) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 828750302433935496) (lf 109960223064122) (lf 122059750096966) (lf 828750302433935496)) (node (lf 4094009373) (lf 900819985864540214) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997)) (node (lf 2056429) (lf 7231916387398939181068) (lf 2056429) (lf 2056429))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 963875879145439290) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 1071944680097038368) (lf 15504007331) (lf 15504007331)) (node (lf 3178789) (lf 792716002487304214) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 720660607472500762) (lf 1597573)) (node (lf 12953329821) (lf 7822194192156302082076) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296242312) (lf 1053958868151468090) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 65427854647335) (lf 138002669289510) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 139271) (lf 3506539) (lf 130849266253860) (lf 139271)) (node (lf 26941055131685) (lf 9150638988642703196188) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 8634112159970596012096) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929871) (lf 6124985639985762959368) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670547) (lf 123154362794024) (lf 1071953475719970864) (lf 117108525670547)) (node (lf 12282388643) (lf 963864884029112364) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 9150639022727563657306) (lf 14564368585) (lf 14564368585)) (node (lf 1859763) (lf 127552476200968) (lf 1859763) (lf 1859763))) (node (node (lf 981870491076804746) (lf 900825483422728203) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140750441873584) (lf 7822320307239519846454) (lf 140750441873584) (lf 140750441873584)) (node (lf 1008928926708973726) (lf 1130514567077117972) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227907) (lf 693635708891643924) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8781623041275036631066) (lf 1409392645)) (node (lf 6644129827) (lf 9150404801462079504412) (lf 6644129827) (lf 6644129827)) (node (lf 1053955576127045770) (lf 1080987063388209210) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803303) (lf 1130514568956166192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 3424633) (lf 882806693175001126) (lf 1433735)) (node (lf 1433647) (lf 105557411708968) (lf 1433647) (lf 1433647)) (node (lf 990910679573217476) (lf 9150566955237920948296) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 131407411994799) (lf 936831194992132104) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 1053936880133685292) (lf 130854232637510) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765561280206010400794) (lf 138000118751274) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130791) (lf 666609715362562060) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 963880280480464968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 8043744286519220420662) (lf 5704851525) (lf 5704851525)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260685) (lf 936839991890591764) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3473749) (lf 1044942876427452448) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8265006121918684200988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 8633977051981774651456) (lf 7449731143) (lf 7449731143)) (node (lf 61030076801067) (lf 16846028870) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14026940557) (lf 3408255) (lf 1071947978161831974) (lf 14026940557)) (node (lf 16040452263) (lf 1117002666804314152) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 8634085149367948017748) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 132507192074449) (lf 127552475922440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563860617) (lf 1008906381418037302) (lf 972891881875374148) (lf 14563860617)) (node (lf 16711688377) (lf 8634085127377715462188) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 137997836664840) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410315186392) (lf 720652910891106316) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1302559) (lf 1035945568885194763) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859683) (lf 137999446999072) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 127553281507348) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3408225) (lf 101166881308708) (lf 352267)) (node (lf 32438747504683) (lf 8634031075386093895708) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670280) (lf 8855401031261475225664) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013707411) (lf 954848891969896476) (lf 7969903260431649685546) (lf 12013707411)) (node (lf 132504104607919) (lf 1117015860944044072) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 9150611998930776129622) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445818463007429755056) (lf 882806691161735176) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320429704) (lf 117656804573242) (lf 127557845057606) (lf 972878685320429704)) (node (lf 532535) (lf 1008906378532044854) (lf 532535) (lf 532535)) (node (lf 6510338139) (lf 1130511268005314572) (lf 6510338139) (lf 6510338139)) (node (lf 1941725) (lf 972878683977744396) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 1117019160485757030) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061188665412) (lf 1035933474257109050) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13134604257418382426180) (lf 138000520839204) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211559) (lf 114361558548502) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3162411) (lf 1044942875756363798) (lf 155659)) (node (lf 10625612834976808796176) (lf 85765799608348) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455598217) (lf 963880277192015930) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307766132933) (lf 16846028836) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1663115) (lf 3391845) (lf 107764488110116) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8265123215508996046876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898621072) (lf 8634058116775067467840) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693613) (lf 5682227753418909384712) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 1053928084040663068) (lf 999900284157935664) (lf 12013756563)) (node (lf 864788446912544912) (lf 7084369473998944649260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441764553) (lf 8486511200076538052698) (lf 119311441764553) (lf 119311441764553)) (node (lf 811059) (lf 127555697967112) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 123154631229498) (lf 8781623067663315697738) (lf 50031738707987)) (node (lf 483359) (lf 1116992771199549494) (lf 483359) (lf 483359)) (node (lf 6376087631) (lf 138004279689228) (lf 6376087631) (lf 6376087631)) (node (lf 210014640652382) (lf 114358605103116) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1204363) (lf 3506491) (lf 828755800259641370) (lf 1204363)) (node (lf 15100813457) (lf 9150359765465805717532) (lf 15100813457) (lf 15100813457)) (node (lf 7181295691) (lf 1035945568885194810) (lf 7181295691) (lf 7181295691)) (node (lf 135805726957799) (lf 1130500274902138922) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 3375473) (lf 130857453862948) (lf 647199)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 7896161336625625464904) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449960551) (lf 936830095480487944) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220741) (lf 136348502523944) (lf 1071984266475061296) (lf 1220741)) (node (lf 1458324) (lf 1053936877918699564) (lf 1458324) (lf 1458324)) (node (lf 16711885001) (lf 9150666047623862812768) (lf 16711885001) (lf 16711885001)) (node (lf 958549) (lf 127557308579848) (lf 958549) (lf 958549))) (node (node (lf 33537319477275) (lf 963875882433953856) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 8633977046484216512566) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1130491477466808342) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 8781343814799604269076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 936839992695898144) (lf 4630814725)) (node (lf 15235113123) (lf 981870486714007580) (lf 15235113123) (lf 15235113123)) (node (lf 6241689613) (lf 1053968763756265530) (lf 6241689613) (lf 6241689613)) (node (lf 136904835899593) (lf 138004279984176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 999900283486847014) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 131948912001064) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 9150639012831959007304) (lf 1761367) (lf 1761367)) (node (lf 1080995317645164718) (lf 693629114103578632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118208171532435) (lf 864791193073483830) (lf 130855843856494) (lf 118208171532435)) (node (lf 1107986675685179542) (lf 9150485875051465343020) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245001371) (lf 138004682154094) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577650871) (lf 936831195260567564) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1117002667811340360) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 9150548930943806783542) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 1130500273828397082) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 792714902975676436) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1071944679626948640) (lf 1122313)) (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 8265096213702441074752) (lf 14966972619) (lf 14966972619)) (node (lf 13355938164705535279146) (lf 138002669584458) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14027071633) (lf 9060024331) (lf 1044953871946547238) (lf 14027071633)) (node (lf 62125695672361) (lf 1117009263874179112) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 9150621005030519259220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057856689) (lf 7969741112153366380552) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416360585) (lf 1080963975456096310) (lf 1044957172494745668) (lf 12416360585)) (node (lf 3959775259) (lf 9150611975841031946284) (lf 3959775259) (lf 3959775259)) (node (lf 6241820701) (lf 138004279656456) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 828753600296828940) (lf 2056427) (lf 2056427))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 8855473083357955145782) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 1130511269347491872) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 936836693489877014) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 972891878788366358) (lf 548883)) (node (lf 10805829789) (lf 1008892084880736284) (lf 10805829789) (lf 10805829789)) (node (lf 128107668971721) (lf 1053952271081603130) (lf 128107668971721) (lf 128107668971721)) (node (lf 129757741859012) (lf 1130496976098770982) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 95118293082253) (lf 3359079) (lf 15570763812) (lf 95118293082253)) (node (lf 129204227498147) (lf 8412724189696705167388) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107619411) (lf 8486511185782886891584) (lf 6107619411) (lf 6107619411)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 100064886702120) (lf 936856486444302384) (lf 46731190509573)) (node (lf 1080969475564880016) (lf 8412535047308448284716) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272279) (lf 8486529214475047567450) (lf 15101272279) (lf 15101272279)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 128649974464519) (lf 1044957173836922968) (lf 85232590957989897410068490)) (node (lf 4362575905) (lf 8043645207327418089526) (lf 4362575905) (lf 4362575905)) (node (lf 123710025195679) (lf 1130491477332590612) (lf 123710025195679) (lf 123710025195679)) (node (lf 17248952545) (lf 999913475881549836) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3277119) (lf 972878684917268506) (lf 1597587)) (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1035947767908483130) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071984270166999206) (lf 138002669322282) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302673) (lf 3482023) (lf 828759099599880230) (lf 1302673)) (node (lf 97318390292621) (lf 864791188308672552) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 8634031099575349706824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449927759) (lf 8781316786604770230280) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670533) (lf 94561892663303) (lf 999906881764573252) (lf 117108525670533)) (node (lf 3691405335) (lf 7822284272944942678060) (lf 3691405335) (lf 3691405335)) (node (lf 51133398212635) (lf 9150639029324633423974) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069837) (lf 1008911878976176192) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624713411) (lf 8043735279319965663286) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 1130500273559961622) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227913) (lf 720657308937617428) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 936845490254118944) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 1053928081825677340) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124504285399777292) (lf 1117021358502264890) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1117024664621465800) (lf 138003608961118) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473613) (lf 3416479) (lf 7969876236634862157862) (lf 3288473613)) (node (lf 7449468967) (lf 981890277923356712) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 8634040113371674230868) (lf 52232641470535) (lf 52232641470535)) (node (lf 202317723713644) (lf 720650711867850760) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10134659209) (lf 900819990360948790) (lf 127558248497246) (lf 10134659209)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1130488177992351752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 206716307161204) (lf 828747003226963980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 121506840682637) (lf 1026937272333533268) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 8634058111277509328950) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 1130514567479771162) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195157) (lf 127555698065428) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 101166210138148) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 8412616103305648078876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573321) (lf 8855392024062220468288) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 117656804573195) (lf 792726997603581994) (lf 1543675923)) (node (lf 62126769446953) (lf 1117010363385823272) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 8486484176279750525014) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 8781415865796572561416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942537) (lf 105562176487482) (lf 127556905418822) (lf 14563942537)) (node (lf 4094124061) (lf 9150638997438796218412) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 1130488178260787212) (lf 14832853149) (lf 14832853149)) (node (lf 761917) (lf 7969759128750899150860) (lf 761917) (lf 761917))) (node (node (lf 6375596055) (lf 1053965467167572064) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 9150666024534118629430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 1130522264463933472) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 828753600967917590) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 720660605190799386) (lf 1138821)) (node (lf 15100813471) (lf 774704901707366428) (lf 15100813471) (lf 15100813471)) (node (lf 1044953874766045380) (lf 981901273039798330) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 56631493189671) (lf 1130511269750145062) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 774698310208405636) (lf 3391851) (lf 111055641034788) (lf 774698310208405636)) (node (lf 1053936882281627786) (lf 9150593952646429409308) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916691) (lf 8634103152771341254720) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 116557292929064) (lf 972874282441424944) (lf 1220755)) (node (lf 1499315) (lf 864785690750566444) (lf 1499315) (lf 1499315)) (node (lf 123709622493385) (lf 8855473103149164445786) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056403) (lf 114358336667656) (lf 2056403) (lf 2056403))) (node (node (lf 711654513434574986) (lf 136348770959418) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695665) (lf 8633941017687197483062) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245099679) (lf 1130500273425743892) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 114359544627226) (lf 1409359877)) (node (lf 3422871587) (lf 8412535038512355262492) (lf 3422871587) (lf 3422871587)) (node (lf 129207314800843) (lf 1026943867054456890) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404901) (lf 1130534359763107882) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433739) (lf 3252619) (lf 7969786164642314584102) (lf 1433739)) (node (lf 1062946280693907596) (lf 1053942375476805672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237781) (lf 8412679177889687191624) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090799) (lf 7231799291609604079624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632915856606773254) (lf 864785695783780396) (lf 118759604551750) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 8412580083304722071596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955625001034) (lf 137999045009434) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 1053947875249963072) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 8634031089679745056822) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1130522263792844822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3375445) (lf 127555698163744) (lf 1105927)) (node (lf 30239321546787) (lf 7822284264148849655836) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 8043681241621995257920) (lf 6375989323) (lf 6375989323)) (node (lf 61030211084331) (lf 1130525565414785092) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 9731940489) (lf 3539325) (lf 972868784883286054) (lf 9731940489)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 9150566961834990714964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 202317723697200) (lf 74771488604168) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 12416458903) (lf 963870385144250422) (lf 999906875724578884) (lf 12416458903)) (node (lf 1581241) (lf 8855419034664868462636) (lf 1581241) (lf 1581241)) (node (lf 6510321755) (lf 1130496974085505032) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185305) (lf 720652908609404940) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990879889489084556) (lf 981902375571374166) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954873085387358340) (lf 8486511180285328752694) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9445746397716005126304) (lf 1130525562596212762) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211543) (lf 1044942875622146068) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3318163) (lf 127554489204772) (lf 1138699)) (node (lf 26940786647049) (lf 8265096193911231774748) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085524113) (lf 8412679173491640680512) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194667) (lf 138004682899566) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570256915) (lf 85771235573788) (lf 127555698245674) (lf 5570256915)) (node (lf 91882494649641645491159056) (lf 1080983764853276712) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287332425) (lf 8634085150467459645526) (lf 53332287332425) (lf 53332287332425)) (node (lf 8892402629997261095088) (lf 936845488643506184) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972865490509791368) (lf 109960491499578) (lf 15570960454) (lf 972865490509791368)) (node (lf 4362559543) (lf 954863182198292534) (lf 4362559543) (lf 4362559543)) (node (lf 1008927827197329564) (lf 1130496974353940492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056413) (lf 936845488911941644) (lf 2056413) (lf 2056413))) (node (node (lf 14966595743) (lf 1035953267681312868) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 981890277923356730) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 1130534359092019232) (lf 15772442819) (lf 15772442819)) (node (lf 3195173) (lf 936845489583030294) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 7969714100451206758426) (lf 1138823)) (node (lf 15100813469) (lf 8412490002516081475612) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874766045320) (lf 1080980466318344250) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13208400242012121219142) (lf 1130522264866586662) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 3539307) (lf 118761215164452) (lf 253969)) (node (lf 26941055131661) (lf 94561892663336) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 9150620994035402981440) (lf 14698569923) (lf 14698569923)) (node (lf 62129856929839) (lf 6493920521460625080328) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408787) (lf 126452897726504) (lf 972891880533196848) (lf 14295408787)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 9150666044325327929434) (lf 16711885013) (lf 16711885013)) (node (lf 1728691) (lf 1071931485487415304) (lf 1728691) (lf 1728691))) (node (node (lf 981871590588432522) (lf 954868679756480519) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140750441873568) (lf 7896107283534492270646) (lf 140750441873568) (lf 140750441873568)) (node (lf 1008928926708908190) (lf 138002669142036) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260675) (lf 6125012668180596998164) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 114359947001888) (lf 2483134469)) (node (lf 11476983971) (lf 864776894657544220) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173398212746) (lf 1117015860944044090) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789404873) (lf 114361021407280) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695879) (lf 3449251) (lf 101166210400294) (lf 1695879)) (node (lf 3288719403) (lf 119852807700520) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217428) (lf 8634085142770878251080) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1080995317913796814) (lf 7969669054559328321544) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14429642899) (lf 1080958477897957420) (lf 972888582535184458) (lf 14429642899)) (node (lf 828762948696850582) (lf 9150449846254446313516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350219) (lf 138000521404464) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 981894678989979720) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778593349) (lf 8265105215404137693238) (lf 6778593349) (lf 6778593349)) (node (lf 123710025113761) (lf 1130491477735243802) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293453) (lf 8781397857995132813332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3490133) (lf 909815090625691680) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8412580074508629049372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 8855337980866691924032) (lf 7449862223) (lf 7449862223)) (node (lf 61030076604459) (lf 138003205521478) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 3441023) (lf 972891879862108198) (lf 10805715081)) (node (lf 1071953480082866342) (lf 963886874261880872) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 999917878962176150) (lf 8855446078252865290324) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132507192074417) (lf 828753600028393480) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139159) (lf 1026920779927552054) (lf 999913479639646276) (lf 14564139159)) (node (lf 4094124075) (lf 8855446056262632734764) (lf 4094124075) (lf 4094124075)) (node (lf 6510321749) (lf 1130514566271811592) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315186360) (lf 936836692818788364) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846491) (lf 1080981567373705302) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404100) (lf 8634103147273783115830) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6913040483) (lf 1130494776672829472) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 972891878654148628) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3440993) (lf 96761721258020) (lf 614411)) (node (lf 58827026571307) (lf 8855392004271011168284) (lf 58827026571307) (lf 58827026571307)) (node (lf 1008921229322158224) (lf 9150548936441364922432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584194661) (lf 138004280361054) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 954848892238331932) (lf 882806693846089776) (lf 14161191059)) (node (lf 106114751766673) (lf 1053967664244621352) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691792317210438565960) (lf 9150621006130030886998) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 958563) (lf 101164197134344) (lf 958563) (lf 958563))) (node (node (lf 972878685320413320) (lf 117657073008698) (lf 127558247759942) (lf 972878685320413320)) (node (lf 532527) (lf 1026920777309962294) (lf 532527) (lf 532527)) (node (lf 53332690001999) (lf 137998105100300) (lf 53332690001999) (lf 53332690001999)) (node (lf 140754267504860) (lf 127555697999884) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 999887088878043286) (lf 1080992562758418538) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12101460469257547055112) (lf 1053947873035026490) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13134604257418382426148) (lf 16845832228) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227943) (lf 972878684648833046) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p41248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6402481db03394c3697792f50ee64bc2985c8a50f8d4c263b9816102ce0e7a983c151029a0e7a982c6e30d894bee3b3899125de4bd41ab87690ee6372497d839e8f531ea442f4487890e16aa981c7290e9d4c062d384cb0af213842ea8cf6a5ff0d5c19052fd91ba21ae467886aa5f707cc10e819a917b22fc45e4859919e216297cc50f0ba94bc61ab839ea5df0e2c3b392f125dd4bd63b392f4a5ef1d9c593837916754bd69788bfea5e701743b3923504ba4a5c6e252f187061d9c1bc8b96a5df0df45c148198516202c40488b711921ffc40c9235252a0df430982f70d961afa976c6cb0d814bae0418767052e0a5401680c124414ba60f99260a46707e491952e781061da407d81c7033949be06c926e8f9f1f3c46487aca5cb371432f8dcea37b46f46a752e38ed21dcc3ba8767238211ac37e86c4a5c3134c07992c0a5bf119406352dd88b63862913c2771bf1363605780b5244d35ae96e8d8d1ad6068c6b74d8d836206946c652dd9b1e36fc0d48d70a5b703546b852d98ece1b0436486cb08a60bd2965cdeb03c236ca357c05d0f8e200405486af04c9496605492591011201e4638806a56b4b2c95a8d76a5af114c95d8798a5ab08d430d8264a5a7017491a82630c3638aa968c1371b594b3e06980cf1a914b3613882751aa54b2e153829f1bf54b263f892c7916e1eba959c05d04ea4aca962c65f1c354b0e22e8e18a583016c054927702794afe3b484c709a6168c71052bd8c36398a95dc7690ece4ae6043843ea56f03540698d50a56b0a746b952b3806e01aa958ce1b0c36396a957c8c90f7148be91782f2a55b370c30d8dcca36b1c2c3b891b5116148fe2ff870b247e2212950d2a125494aae4648808a4eb49d43ff52a980ba4a52953c0cf054e0bca952c0810092024a951c7670d36311a950c77702aa4a7e0a781d4a5231ddc024804b03b11e9623092908f33116422e8e5a800b1fec40187990f4a1eac4218004a53b1f140544005800a01ba94dc8b7107d4a6602e805f1c314a5e1178298a52b08d412f529387560fc2948c081251f1da43b3843ea51b38ec945c3ab09a60fc2944c02d05314a1e9308de2a50b117471d5233810648ca941c7d9026d4a060358001026d0bd617a80a8a4ff021c23080c6a4fb49dc05447a18f4202a293dc8b70fb149e63b38ad30d362b5293bc7d924eb22dc3e247a18f421f1a17ac7c905ea207e3d2881e800b00141f5527380f601f46e2527181a63582937c0810396489a936c8c70fa9364604081a10346024c0278d90a4d701ac934c0a9245748ac3d547e7914a1f9a700ce011aa60fdc70152678716081a932c8010f431e843ed8136a48b49143fd52398ed248c473b88ad2471498e0f38136a4c3070c928525f918e1fea92ec8c90fc5496e463883aa4b323243e152578fda082292ac0d524a7081c054922b0fd949463b4924f8106066a914d229034a02046c4524d815e0c1a925c7db114a2002924c13700d6491e3ea9245918e1eaa921c7ef248323243e7523f91b622c291ec8cf112d48ee40180a90f4a1f22919c769246548e68e08e80a46f020c9195235846a0972919c101033d48c6178922f815248b640b922b918e1f02914c1a1034606946d18d89244f013c04948ad88b639923d3c7a7115948963ba8715009a183a911c04d238548863b4921f8106067a90ec4fd23f5486e12082430e414866320875c8f531ea446144d78e6e0f9c26b520d862e0c8a2d6c7710b5a483446652178e820d3c3b043538e821e341a98760a4031e249005215828a138a909c5ab0e4e122c43f885b0959208646d8820a4230d6c191520f8b522164906c8cf10f9482e2488509241315d409284bea40f1cfc28a92058f1a480e1ac8760916b22d4385485b917e216a413c8711106209a434c8db10d1480631e875ca3ff039418351fd8c921d72430c8db10c1236618282fd018d1b6636c877e914f1e1c36788d911b6229a8fdc74d23f316a4243c8bd117e21fa23ec47d0166121a8fbc6090efa12f28fac72709da122c25551f3803200bc1eb51f18f161d928f7c7fb118e205a8f6c0af0166167a8f5c84123d322943ed51e7817202fc01951e58ee2222445f88d0a3c71cfc2cc51e18de61bf416b91df88d6031a8eec46303ee166a8edc78d0ec9476639e8762a3af14ac8e091bca3ab01842098074a3a714843b251d188c612128e7c061081a01d28e6c0e5072a0c3a8e5c2d70d8d1396272871109bd47262e785c70efd471e2de85b50efd47162318485015e167a8decd5f0a6635922cec087075e46f22ccc59d018616628e1c06101c6101c03a51c183ee16fc8dfc4630b3d46f6230843aa3771c7c19051b98ab610b433d91b78a6e1dc443491b591b6232a8d9c2db052946c611f8290a35f1c8c3a785ff235b22ec443c8cf110d20563b88815115e234a8d5c55b085a14f28d4c46f08ee031a8d3c8db11b133e63c5835519bf14943b04cd199a2337c2778cf899a313cc27c8cd08ea31c8c3978750a34b46941b5837314a14696532836f1801468e1b983751679468653283711449467e24a84970065467634e869f0151466e34182eb0dad46662ab857b091e14da8c8c4f12321465e3408561089546568ca84f309ea31628cacc5509fa31d28c9d193173e13f45df519389e613d45d1474d8e461d328c8c3e707f9) (q (ReplayFast.packedGroup 6 0x40778e45033a368418381a125ce0a6c0468d84a6734d040fd8e3300fa030c06080b50ed21d9c9cd8e6b0886398401783af08ba067472b8e731d02068401d83f70f4a1b146c286e326720a7c722539b88aa39821bdc37b03f60cac12a8e21268238cc0c093290186030405d80b50ed21d9c1348e7f0062095c2218e812717197c735437b84aa07cc0ee80c3018202d402c87690ece4e2c9748ddf25ba4e6470b8e0f25d60a6414d802d006206742218df90342386c03f837b11921ee40468d7526a238441c882c304ee48c21bdc7c30fde02a41bd82069c2f095496e926525d2060499481dd0186030402c876700fa0b2405487c5116e20fc70b8e1b0cbe38943648613251638629ccc035006e35d49738d929c2f095496e9265018602d402c87690ece110c70c83a5075e134c1f483f71c2d4e2e06180b50ed21d9c9c5939588ae116c9c6c43f1cb54e2e9c5883f116e1f149a081f303ba01649ca8de101a24e3471a807f04ae02a49cbc2d11c6d4e569c5883f116e1f140c0932903e6077406180c100b2019c3b3807d059202a406892b71bc637b49c693938cbe4c146fb539187220bda700c0c3016a016403387690ece38142218e03074a0ebc2698e0107d14e3e9a08dfaa7174e2c9c6d341065607cc0ee80c3018202ec05a80590ed21d9c134802d0062067422181a11bd638b4068807d059202a43e088c70fda0df4103538ba6820cac93281812652030405d80592716197c1378613251638aa9c5c32b24ca030405d805904de184c9458e6504ae398a9bac2771c154dc61fb83eaa63b184c135531987160c3a932d23303f636e412a8dab1b764c6412bc0c301821d9c31486c884ab07cc0fd923303ba030402c825724ca369c6dc80d1059a4db412a937101521f1445b87ff26e6252606080b50ece48d412e92971b5909569199265059a07cc6d380d104ae1c643868255069201643b983a11b5e09d41c88949263949960f9806724ca4dd49c4c0d1256e378a9bad26526ea09d41398dfca6eb095c0ee82cd24914d9606080b50ece48d412e92971bc1492602c928110ee200c12e800d00064922932c25703f6077406080b500b21d9c9b282cd24ca4dd49408877100648d412e92971c654a0602c87b30fba4a02932d365059a095c0f981dd0182016406880cb1ae24b9c9a88d8f1bc203bc9329234a6eb4d94166825703ba030c06080590ece4dd445287c71002097413180090c2602a4364938788be22b29bac257270e4df49ba5275a4ea098a9bac1f3018603043b39374a70f4d9412b92330e321c3412a83490ed22aca9c2cdf30dbe37da9c1c76927030de45bd537f887e39aa9bec7f30fb6077405a80590ed204dc09d80ed0af606740d08208a6cb03040579365061e09cc0fd8e091c161e1436f8e0ca6cb07cc139933b03f6030c060876707164d946fd8e0925d60c04362937b8f0a38329bcc7851c6d4d9612b8181265207cc0fd81dd0186030402c876726ca22943ed87f326d637c49bacdf30f0a4d346fb536b83ba02d402c8769026e081c076936a84af0ccc0f9923300b21dcc6d380d1059a095c1d0936704ea0e4498e838312e14c7691981f31b4e0e440fd8db926da077406080a90f82231c40b82f70d964c72215cdb5260a36f212bd23326ea35b401a81fb1b724db416681f31b4e03440ee805901824dc405487c311921e6c3e088c70fda1eac3db8181265202bc05a876900d6095c215819d0342081c046937787160a6c183442ba466030c05a87690ece00bc0768443002610ac6d95375a46607ec6dc936d059a07cc6d380d103ba0164060937101521f0446387ab25ce362c01b806b26e709cc6d4537180fa01e46d6936fa6a235b29b6c45b1b614dae0d0819ca6d3115c0545367866636ba933c1dd015e03043ba82b91bba499c1835365858e08d403e87670f8e200405482650c261aa436488ad1d014d8e07981e700fa0d9c1998189266a4d8693d87e4a6bf4bbc5ff480f8f920a1443b880ea6bb1b7c360535b85ae1b229abd3571bb54d662218e04a6af0d9c71b53558dbe4732422c83110894d4e15e93510592383a9a8c0810ece0abc14a534f8ece114c9618e2505ae4d3636f86c4a6971f0c054534985ae1bca9a3c7cf02214ba606880cb1bbe4ba46ba534581e203bc6e192331b554d0e1b38e26a683021498f533fa592081a99ec36703114ce602c80cb26714cee0688ddca67302340369337a58e1eea99ac0f3026d4cce1b38284a663155c247857b0a714cbe07281f324420084016923301061c64386834905aa09ac06386b9061d4c2e98580a8a6071c8c98146b98d721c54386862a8337020c3bb876905aa0c1c05780db0336488407d81daa65b0dc41728392a6571dd43b382bb05720b4c14c531f8ece4c7a994d2fb26420d3491987190e1a0d0a411c8cf10454c9e02c80d103c2081c09b927b0fe14c963bb87690ee616642d1846f0bb54c063bb870d0ee61d9c38b9300a64721dc3df5321a5f60d346e4531f847e0b6414c47a3901e004c43b87a2a63b48cc3b380c303f61b1498dcdb926331e146de531785aa09a298ac74f261b1dc445d88cf119920164578804a5f74c341c192faa6271c3438b931189ce056426e530da5de4bd43b48767179e2594986821d042a08a40cd8bd90afa375c8e08dd0a45702a4915806ca61f) (ReplayFast.packedGroup 6 0x4d9440188770fba4cd299cc81d04c204d412a87190e1a0ccc1a49339268a20049c19388a64701ec16680c1016a01643b38367030a38cc14c829526a208bc14d8d8504ba032c01a808d2646200a9c4c37915594e0e1398e0890030ccc16681dd00b207dc99a87db114a20049b282731bb94df614d8284a6a71bbc187534f916e1f6499a53459bae07dc6df5339866604d412a857903fe4e0c1bc92e98afa085c5be481d84c204d412a80c3018202d43b487190e1a1d9c38b8dc31bbe07dc1a48e21103a49942998e1b08863864273803109a60a647078367251f0df45bc526586fa4e0a40ec2611bbe07dc71092dd018204d438c870d069209546e1807b03ba030c05a80590ed21d9c40e8e250d8a1b2c9328e0f05320a54018829b0886386c29992830602384406982c305e94a0e3b49281971e0e0c5fb526584c2377c0fb8e21026a09546e187690e1a1c5c1b3926517ee16142738bf4a4cb03041308ddf0592030c3b3881d1c4a1b1436581f71c424b749328e11072a3852932c2551b8601ec0ee805901a60bd46c9c29d1bf120761308ddf03ee0e063c28e2086f70164139803900d509860ee8381103a1abc1bd80d1018202d402c8767059a49241398261052a364c99a87d9116e20b41c483671bf5364e12a80c1015e371c6ec830b0dde3742130c81d03ba0e0435781350e321c341a4837b04aa030c06087150ece364c9948dc704c20c043628ddb255a18d434d8be69b27077406882cd249209cc10080c3018201643b487730ece01ec0799335264e1f6c3ec88a5116e09843e3882d07420c0405483890d8a06147068bcf0d3a2f4240ec381040204d412a81ff06f603440ee80c100b2370c079933524ca4c9c3ec8d750342068c45b8d93105a363440e8e0f0592499e1b383888703080409a825503fe0dec06881dd018201641998dc300f603cc70a92651aea0e040d081a31b26363414d881d1c1e0b241b38df902d600e41198e1f050a202c40488b711921ebc3ec87ef00da04e4278820c903b0a6c02c93511c2237e4161827700720bc403592c710350e069328d7504aa370c1bd80d103ba030405a80590ece081c70b87f307020d9c4528e0f103a0a549a8829b1c2237e413b82f0a4cb09546e1807b06f603440ee80c1016a01643b381a5040e385c3f98367114a383c3de8295053600d40464e1781e601ec3ea8188901b013c04a47d58ed21f943f188b711921f643f781390412131c2d2859886f70df41c580d104aa077405780c100b209846e1807b266a1f543ed88c7114a1edc3d587c706f602a46fc803900d609dc708830726a60a6c4068d748d5300d4406437b8186030438a870d0ece4b0c71286c9072238449a7863084c309541bd8dc101a209540ee80c3018201643b382730462492494082cf10ee376c401826086f70774357837b01a2016499a87d5118e1eac3548d7b1bfa00d4139806a8d5f034413a82c124911aa602c81dd266a1f6c45288010faa231c3d587b706f6034406180c10ece1aa4357924900d60b3c00180391c1a09861308e0b8c261b22357c0d1015e030402c8273060e0c3c14d8e170d5e0b3c70686df1c15385e03d80c1016a1d9c1178003053235dc406c1a501191abe03d81dd1002030c060876704ca184c36486af1c191aa602c81dd266a1f6c452880d00f602bc0608235058e0c1c14d933286f703440ee80af018201641bd807b266a1f543ed88c7114a1eac3e38801101a385c13a82731bfa4d44183830f053637ec7058235058e1b7c14380a904ca1aa47064e1781a2077406180c100b21d9c924806b05820b1c1678003007237f413093510c261b2471b437b81a209540ee80c106f6492416082c71b8e4d446e2437b84aa09cc6e0427f818602d4947425583ba030c06080b50ed21c643868767246607ec0f9825524ca0dec13f834925d238846ef93991c2e383c9758299053600b4018819d0886068470d807f24ce0e449c18e1126fa4d444528d750f7a0232933d39925d2081c99387f3268a22946c987bd25ce02346ba427f818602d43b4876726824ce4933939504fd499e03e807900fe35dc71687a51c5d09fe9a0837b24ca07cc0ee805904fe3784068938901521f1493388b700024a0a9c4d341018603043b382d1058638dc71386c526d71b8c7175267a4ca07cc9a08de101a24ce41bd81dd015e030405a80590ed21f043e288c7116e1edc3f687d9026e4dac076838b0722067471381a1060e4e4c14d808c84ff499c1bd926503ba016413f8001271109fe933837b24ca077405a80590ed209fc0ce80ed271304dc3ed88a50f8e4e72933c1f300ce034495b80cb24ce378a13fc1f300ce09fc9c4827f0592068499c837b24ca07cc0ee805901521f043e29393118e22dc9cf87ed0fb20a7c09d93a11bc509fe0d0933903ba016413f9267273a4e4e1bd926503e6077402c87c10f8a231c45b87ed0fb204dc09d80ef27264e862c08208a72735c49738d8ea4cf060499481f3018603043b380d11bda35c43d293931bd509fe0d0934103024ca40f981dd00b20224065939f04fe0a8405487c1118e1fb4933539f8196077402c808d0f7223243e1939d859202a299cd34106f649940f981fb03ba02bc06080b500b21da46f88e3301a201f4164933901521f043e288c7116e1edc3f687d926d604dc1c5839101da))) (q (ReplayFast.packedGroup 6 0x206c14f8391245a4bdc17a86ad1bb5206e12a81fd026a4d040ee80591b8a36b40d2839101e6385c1c193268f5f016401c827700d61ebc45b881b2721364609a934104aa077405780591c1207f46d48dc11ae636446fd83671c2d48ee3e080a884c304d412b937524764ba414f87730eea04d412b86fd0d9609549a0927303ba016473182611b0e11543d28e6ca5d304d412b842aa47704d412b93411c6a1dcc3ba813504ae1bf49a0923b056e1e94365825524e6077402c82bf25d20e446e68dcf08aa0bd2974c2bf0ee61dd409a82570dfa4d0491d82b70f4a1d9c365820104aa49cc0ee80590ed20e841c8836705ea2fdc5ff842f1cd948ee09a825704024d0412a87730742376471a922d87220d9c58b51ef818602d43b48767272a1b2c12a8135268249cc0ee805923de0b0c916827726f547be12a8135268249cc0ee805904ae4dd4161922c88574d0471a4261a68238d415f922c826b030c060876708561b1409a8e230dba387209ac0c10ece10ac09a81f504c202d402c91ef1be20344979923b1c8a0e449cf822f046a0a6471951efa3de030c060876708561b24309813503ea09540ee80b500b21da497992e91b7e034499c9365053200c41178443129201fc6e75365a4e6371411a8948a673116c6e652e9a5e647bc06180c10ece10ac36486130d8a04d40fa81dd00b201ec9749339269a252422d8de8a69b034c6f186e31bd94ce606080b50ece08bc11a939ca5d3034403d92f323de030c3b380c108561b1436581dd00b248ec99c92e9245b02a41c8922d05ed4ce60608767016a116c71d8391273e08bc11a82991c554bce13a92e8903b20746ec52e981861d9c060842b0d8a48ec72386dd1c8148ee061876701821b2438a870d103a18c28f7c2cd08560b0c708881d1c4510ae215919d85a20b34712442b885604d40fa826104aa077406080b500b21d9c8ce8e251bb637dc74088ad00f602a43e088c70fea47bc71b8299052a08bc14d8e0d04e600e412751ef84aa376c03d81dd00b222b405487c3119220243f180c3015e02d43b4876706ce08d4142829b24520634299843f1cdd4676215826104aa1e147108dd7233a38cc1b391ef08ba39828f7d19d1c6608d412a8dd700f6077406180b500b21da43b380a90f861f1446488b7101220fc145865f1cd6110c73083a5075e186c72bd3711cad467612a8dd700f6077406180c1016a01643b48767053200c411784431c1239ac13984591292186c7304aad8a6638f2163c7690ece0b1a3dfc65f186110ae09a81f504c2095406087690ece034406980cb1b7e37c46fb8de31ae237b49a887a51bc20b1e6f583670cbe14cc618413584c204d412a81dd018201646d28dab1b7201ec215936d058e36b46d48273155a36f416787bf1292034c065936f1b5d2ab609a82551b4a09846dc80c30ece03046d58da904e64db4215807b03ba016436486c50c2637f41668949a476097a163c13504c236e49b68dab085609546d2807b03ba030c06080590ece0b1c4a48dbd0d921b143098aad04be200c43b87c9015237f60698daf0dc636d2556c2751b5e20746dd4949826a09843c28db884c304d40fe8dab26e60982416c7150e1a1d9c31a8c46903b030c06087672699098609a81fd1b5607dc6d387190e1a0d2413092ef24ca10ac12a8da500f60b3406881dd0186016440e880310ee1f24054842f257636ca40ec2cd10030df412e4261826a07f46d5842b059a030c06080590ece098412f86130d9236f43dfc61b1b6110ae06080b50ece08bc11a82991b59098602c813503fa09546d28dab03ee369c068826100f60b3438c870d0692077406180c10ee61d9c40187fb10ee231c3e4881708564d9c1d082f725ea1b2c8ce86c51b7910ae0fe813503ee369c06882551b4a01ec6d582cd03ba016440188770f9202a43ff88b710161efc06180c10e2a1c343b3842b1b5a08d41b3828b0d5a36f4354c6c90d8a1b7c318442b84aa07f46d2807b03ee369c06880c1016a1d9c14a935105361aa46b6426180f60b340ee80c3018202d43b487671292200c3fd87ff10ee231c45b87c9102e20b4054838906ce36b414c829500620a6c22182f11b6636bc22c842a826b1c64386813504c2207499c8333069237f49798aad10020ccc09a825503fe47bc0798333059a030c06080b500b21d9c97483672646098c12e8613045e1b2414c9378a64707743b4880310ee1f7409e85810b0a4a0c10c8bc8a47311746f451ef84aa07fc7278e45072a4a0c9918b72955b098440e9339066604d438c870d069237f497982cd00b2034c8f7923910022ab47404801866637f440092f2955b01ec16693651c660d9c556536583ba030c06080b50ed21d9c14c829500620a6c221923108b239aa91cc059059a0ccc6fe80d323de4bcc03d825503ba030405a936525d21e143b3923926ae4d1614d8294a3df030c06087670d921b1430986cb23de098a979c2cd04aa030c06080b50ece4d1497987fb118e205c3c28ddb0d8a1b2c9c18dc701a60bda9c1c0c30ece030436282550dbe37626fec25504e637041398ddd04e609d419981f727064ba46fe8dff072a4a0c0c2857d1456084c5c852e98ed24ba45bd539f8582030c06087670d921b1430986cb04be47be8f782f6a73b0a646f053938262130a459c8cf11661c2a9b2c05903ba) (q (ReplayFast.packedGroup 6 0x2d42688367031e36840068d7d050a0a6c0498d8289a309fc09a832fa68238ba0d3c27f0eee1dcc40685a50bae07f41978ded0aba060c12a8135268249cc6fd81dd00b2095c91c80a90f8a22dc3ec81a3273a362c24781a6865f09fc3b98777101a175c0fe85a5026a4d0412a927304ae48e46fd81dd00b202a43e188c9101206143e288b71b4215740c181a10fb202bc05a8d7d272a4e5c26881a7012a35c20d3c27f04aa04d49a092731bf6077402c8257247202a43e288b70fb21f0446387ed034e4cd4106832b25de39dc7178d430cae1974197480d826a4d0412a927304ae48e46fd81dd00b202a43e188c9101206143e288b71b42060c0d087d90ed220340fe8599098e4e5c9ce81391b4d4e760d1938f1b154e5e12a8135268249cc0ee938f272b36b46b68da91b1a4df6119937ca71f016409c4da1834a37846ee823305420a12406c25704aa06140ff880d0346368438c8151064136866d187851b414ba606180af016a1da43b3843f012a36042998d849afb04d49a08257247237ec0c3825524e6077405780c10176014c0278d7726ee35f2406c1352682095c91c8dfb030e095493981dd018602bc06080bb016a1da43b38df71bc237c49bb82c71bce0ebc221427f84aa04d49a092731bf6077402c8257247202a43e288b70fb21f0446387ed04fe4dbc9c78e371b223784974880d1c2f385c40d480d826a4d0405780b50342068c4068d94a71f095c13f936f04aa04d49a092731bf6077402c923901521f0c464880906ce4e54142829b271d4e5612b827f26de0d9c12a8135268249cc6fd81dd00b248e405487c7114a20bc0c380af018202ec1179319a68248e438a870d04d609a4315832b0dde4c641c4538f84ae09fc9b7836704aa04d49a092731bf6077402c923901521f1c452882f030e02bc06080bb0e2a1c34185937f0dde18aa9c1c255026a4d049398dfb03ba016412b923901521f1c452882f0f8a22dc41f8187015e030405d83eb0c264dfe137830706560e2c1c4537780b202a43e388a5105e1f1445b883f0f86232440483f7074e0fac309826b04de08bc195828526ee0e229bac38b060d4dce6dc8da11b0a03cc0d48188a6e308f411d868923694dbe09a934104aa4db699492e51bb54d6632f8432a63b0d94979c3612369385e12a8135268237140ee80591c2d4ba609a93411bc209546e281dd00b235dc0d287851c66385e0fe8dad266a385c93cc377040d48e61649396a3df1f1445b883f074a00c402c83f7263a0faa72bcdcb00760fdc0364dfb84ae04d49a0825503ba016422e845b0f32376c71b8e811cee1e940fb81fd1b120d9c6fb8dbd034a385a6f9c43f1ccd095e0c380c30ece030436286e3026a095c73a48ad86ea46d2352c2c906ce003c008818f08620a2a0c3c1871c8e09540c38dc7026a4d04713836703ba01643ba82571c921a946f187851c8a07f46d78e170342068c0d28d971af60ad46c646a583ee0cd63c28e44830f095409a934124e6077406180c1016a01643b48767066a1b2412b86130586061c0fa81f70d4a02a43e288b7107e22b473f8dbb2516134c73683f1074a110a456c255026a4d0493982c303ba016405487c311921f8c0618dcd1cc238ac6d8836701e6063c29987afa576396a352c0c3016a1da43b386a51cc2115c9c646a5818602d43b4876708b611549bf4187866a04d412b81871be50cd6352813526820b0c0c3825524e6077402c87730ece22b419a80a91bf61f146df8de1074222dc1b38bff107e197c3d74dfb83ee061c09a934105861a94456825524e6077402c80a90f82231c40b87851c6637ec70448ad84aa04d49a0927303ba01646fb8e3703ee3a0445680a90f82231c40b8e0d1bf709dc14e82f08d4b04d49a082c3030e095493981dd018602d402c87690ece1a946ed8df726ae07d40fb8dbd1d0203cc45680a90f861f1446488b70fc620fc0c785331cde110c73283a5075e134c1f483f71cb11a9602c8255026a061c9a082c324e607743528dfb0cbe0cd405487c5116e20fc3d7c335018602d402c87690ece1e1435387af03ee37ac2218de9074a0ebc1f583f71bcd1ebe06180b500b21da43b38e6b088639841d283af1cad0cd691c845f0f5d0cbe19a832f23691a9693993210d4a37ee6f08d9183ee206e3c28e328d4b07741b387850d4a202446487c3015248e43d7c45d03ee3982352c76705120b94562426189a64b020c3c39104c204d4061876701821b143b982010742061c3d79341058609543ba86a51bb638dc15a922c8d4b095409a934124e6077406180c1017602d402c87690ece1a949188277103609a49c792f50062197c9ac481b84aa04d49a0927303ba016435280a90f8e229441787c1118e1fb43b4876706560e2434d9321190e061410347af85ce0bac55e82e705d6030c3b380c10d8a095409a934124f24d5a0c3c773040204d406187670182098436283a1268209543b487af072232246008ca1050638dc6e28785030e06141c18e3303fa4c9c6d647af826a4d0406187670182098436282c30ee608041d0825503ba01641c892730ece0bd46008ca10d5a4d5a130c20104aa04d49a0927303ba01643b987750d9647bc13086f907420b0c3d7829b056e1e943cc839105e91e663cc8e6508aa39ba3d7c6cb04aa04d49a0927303ba01643d78e091b22) (ReplayFast.packedGroup 6 0x9d40f4934d085e20629a6c46500b21d9c4a48613269a1afa9b7c58708ca095c3b386c5269b1b7473f45879ce6095e12b934d018a02dc29981eb00f61da43b3843f0b0d4cee06980cb1af5161e16d82dd05ae0af406280591c5a38f470d80d304ea4cec11a87670d7e184c2c38948a6d708d49abc27512914d36299825708ca4aec99ec4650ece1b1499dc6dd1cd91efe3b380850532008c3df522b9b020adc6ccc29f24591efe3ba8767010a0a543df80c684ab0004036401f84aa007c05e8d98803f1d9c1b38d991c66008c00f82989bfb00940634d99826a1dd43b383671c66021416d82951ce6119436280c70dc61efe06e82ba858f02143b382db053200c43b48469088509561b385330ed21d9c12a82578a661da43b381871ccd095623281a7257238b20d3c4650e2a1c343b38085263e0b6c36286c90dba18c20c3c08708d210fa09ac7670182030c12a818701a6032c09a8dc71ade37443d2930526dd04d60c380d3018603043b48767034e07dc12b92bb058e35f46fe81351cd63a041b387be826b1e14163876924560304061818701a6095c6be81a703ea36f473b81351846132c2c08e7d0b9630aa09ac1dd04aa04d49a09273058e069c0fa8dfd0182030c0c380d304ae35f46cc87e5116e1f646de80f300b24c6e2638138a4570d9c6fec0c1018604d40c380d304ae35f40d381f71bf74d044064d7d8ece1b146be8e3a858f061c06580c304ae4aec0d381f701a603041638e651c2e095c0d381f70a6639826c8c5cb08fd0b1e3b386c50f46397212bc1a703ee07d40c380cb026a4d043b4870d0ece1c5c27382c704ae20341b38c31184637cc32f8d91155937ce74084d31b79095e16381a703ee061c0658d9104ae2ab26c8cd910f0a36143d28e729b2336243d28e76955b385c7374257826a4d040c380cb034e07dc268836703ea2ab407982c70142095493983ab0a663a0432f82571c112ab66d08d6d0f4a36d2268ce331aee38bc29987a51c590b1e38b81a703ee1c340fa84e7030e034c09a9341018603043b487670d8a37f416384d1155a1b8c9a187d51c892ab63b48e7306ce1f562698c2289a3061c06980c30ece030436281a703ee032c26887a38dc635ec72287a5155913460d380c30ece07dc05a87691ce614cc6f942c7a6d6389a0d3c18701a2032c6b88ded0f4a37ac09a93411bc2069c6fb865f0ed21d9c1638367085230c2163c18701a2032c6b88ded0f4a37ac09a93411bc2069c6fb865f0142095493982c706ce37c40fe8da701e64cec12bc059007208cc3d1828a834f061c06880c301821d9c9a686c4830f09540d38dcd034e061c12a8135268249cc0ee805909a2095c0fa81f71bf6364405487c311921f8c3ea4d99a63636f23eacdb1263638aa12bd22b0faa095c26881a70ed21d9c6cc933d06ce30c43568e64a67b366409a81a71bf609549a0927303ba016405487c3119220246c6531b81e64ba61b3818ea45704d491581a71bf548ae12b8135030e069c6c884d104aa4d0493981dd00b202a43e188c910121f8c93981dd245606341b3880ca45720346c6c3671b1948a63c2938aa3df37dc91483670536063c00682848f971f2c0544e178f0a39aa700c55d06ce197c299853505120a2c6a2878106ea4dc26d0cdb90a6636ca3d7c7851cc1134606181a709a207dc05a87690ece3984299938c89a313443d787d583fa069c12a8135268249cc0ee80591bd236c46d080f30fa937ee16493411c5536866d88e2b01e64cf23d7cda104ae069c0618e6508b21eba6d4c8b70f39368609a934104ae48e40c281a704aa04d49a0927303ba016405487c3119220246cc8d8d834237a40d181a51b3635fc6c6937d1c05366609a9341034e38aa6c8c0c3018236449c38e609b231d9c3628d7d8dc63972268c1a704ae09fe73087851cc9069e6fd825704aa04d49a0927303ba016491c80a90f8623243f1880909a2069c0fa81f7103609fc6be8189101a003407880f3050a362c14d926f1b520a846b64d7d826a4d0412a935706ce364240dd2731036063c079931a90374d5c1b3881a84ff068412a8135268249cc6fd81dd00b2095c91c80a909a2069c0fb81f50f8a22dc41f87c3119220243f18185101a09fc6be8da11c020a6c1428d99046636a2700c0af016a02626d0d3730f0a36226bec08903524dcc3c28da284ff077409a8255268249cc6fd82572472016405484d1034e07dc13f8d7d25d1366612a8135268249cc142828904663834704865f1c0109fe09a825704aa4d049398dfb03ba016491c80a909a2069c01a827f1b320fe40b28e709b33095409a934124e637ec0ee805904ae48e4915480d903638da268cdfb04ae04d412a80c3018202ec05a87690ece4dbc22191ef075e372a0d3c255026a4d049398dfb03ba016412b923901521f1445b87d90f82231c3f681a709a238dc70b8de089a3069c13f8255026a4d049398dfb03ba016412b923901521f0c46488090fc60d9c0c4800f001a03cc142829b27060fe47388db502a603c46cf41a784aa04d49a092731bf6077402c8257247202a43e188c910121f8c0c380af018202ec05a81a1034e13446b5865d06ce4ddc0c7800d01e20a146cc829b00a2024a32ecde103463652268c1a7034209fc12a8135268249cc6fd81dd00b2095c91c80a90f86232440487e3015e)))) (q (q (ReplayFast.packedGroup 6 0x350616e93a70d8910961fc83f71ca9004600f80110306396c2128010847b0e445ff41838ed204d4229859f0b4a07a402c84550f320eb473391c1267a37ac16b82dd1c7a386c13a839100e24b24106401183060b240f4807b00b202a43e188c90fc62024008823d0476396a11ec011003e08f47328e631a82396a731c76705ba1b243148e629a83060c164807b03d2016405487c3119220241b38e19046a10b4145458783d201ec2c34d3b8666251230ec7670d8a1b8c30cc6df1ce908f62358e648023060c164807b03d2016405487c5116e20fc3e188c910121f8c1b3801f0af204d43b486190476350411e85a30b3e131c1d6801107d10eb61fc8e690b6e399a008c8090fc601ec0078011075a062414582850aba0dd432b91b6847b060c164807b03d2016405487c311921f8c40486190476007c2318e6684770d9c16481e900f614d4297865f05160a24344800d046608f411d878103120dd469d91b48c33007c3b987750ece186430e8e7b1cde11ac16e86c5267a4e9e36486290df939ee0c182c900f607a402c80a90f8a22dc41f87c3119220243f1801f026a1da435293a9018a0b742d193a70b3d187630c8183059201ec0f4805901521f1445b87ff0f8623244048367003e15e473d8e1b1c7a08d413a828b050a4a5433e85e70cc6187444bc897119e4eae46e87869cf7060c164807b03d2016405487c5116e20fc3e188c910121f8c3e088c7102e09ec00f81350ed21d9c35293a3274a168c2cf82df098e0fa41f883f90c261afc36593ab0b6e1b7473d53ab9c3a390473882750b764e446f646198c320b549d48e6f267a399a9d4c183059201ec0f4805901521f1445b883f0f86232440487e3003e1a949d24619803e1c543868767275239bc2358618a753060c164807b03d2016405487c5116e20fc3e188c910121f8c00f81350ed21a949d193a50b46167c16b93a7898e39dc1f485b71cfb0fe473e53a5826a01643b487672746168c2cf84c707d20fc41fc86130d9239dc2db8e7ca747118c2358e768307007c3b4876703064e860438e0aa71b021c3b487671c17119c21f4183803e382c3cc938d05a207a400f807b00b202a43e288b7107e060c9a08e2d1c5638c69a083ab274204d402c87690b46167c26383e907f238c29d0d3411aff118c7174183a71a0b440f4801f272e060c6bf81e900f63864168805901524dc63e088c70f560dec7014e1f9bd2470472e4d7f85a201ec0f4805901521f1445b87ff0f82231c3d58d7f1c364ac471e827504be000c0354d7f80f6016405487c5116e20fc09a8769075635cc708824f018a168c2cf84c707d20fe43face1f0b6e3872127c0850f82231c3fa8767052a0a6414d822f1bf200e413b824e9ae70eac042805901521f1445b883f026a1da43b3861b07e2131c2d180c508c60a64720822f26ad060e042807b00b202a43b382d304c60a5414c829b045e060c72d87c311921e6c3e088c70f6e01ec02c8e031afe00e49b8418380f6016405487c311921e6c3e088c70f6e35cc01c939d1c3635d41d58182a73b016430d8273129135ce3e188c90f361f0446387b700f601647028d73075600d40c1c18301194e5e168807b03d2016405487c5116e20fc7168e0f1c5604d402c87690756186c1f884c71c5e4e5623185a2a71b007c70587991c6e021498f919d03d201ec02c937d01514e2e26392c0a707118c2db859ea6fb1f0446387ab1c6e021498f8e2506f63832705c76708d6382c9a082dd26e71b243148e349c171b3473f92f31c154d4613a924986664922979ce011c56069c72e4e0188aa380273fc2c3059a3842705c6cd08d607a403d80590ece02a43e288b7107e1ffc73f8e2b25e60b6c70552f380b21d9c70c8e2b1c76021416d829904ea08bc12f4e7f8ed204d423585a3098e167c02c87671c020eac1f883e90c260fe436482db1c6338bc2db8e309c0338b40d38e668d9b11ac354c7150e1a1d9c30cc2d70d51161e07983332581007e2c3801f046f1d9c3b48087269a39ca00fc01f0b0e3a04735823701a2034c0658df11c8a361473982631c66197c1b3838d1cfe0b5437791cd1c9d18563778e7e871b388474087150e1a1d9c730832d8c6a0aa630d8c4684c70b4c9a842378b0e39ac00f85871d02116403d805903d20b4405487c311921f8c4048237268238cc32f83671c020a2c0068188846f007c2c38e8108b201ec0f4805905a202a43e188c91012388411b8e330cbe0d9c11a828a846f161c710801f1d02116403d81e900b20b44054852f0a6a35149b98e4504ea0aa436682371cc108e632d91b4846f116403d81e905a202a43e288b70ffe20fc38a870d0756186c31a894907e2098c951823704721cec97942a9810a0b4405487c5116e1ffc3e088c7102e35143b382f7245e0e3414d8297045e252412e8e090c32185419682a923694dce04287c311921e6c3e088c70f6e161c03d80590ece0b4c9a882950532361414d822f006a4dc604684290307060c0094587803e161c3c280870ed21d9c9a68e76a6df02cc187534d88c210fa6fec0870ed21d9c23080e91bfa110a40cc0591c4a39947248e5904ea00ec1fb806e8b0f007c29981878f0a39ba00fc7690ece061c00f425788d24aea00fc257003e01ec02c87671cd6161c232936f057a0b5c16e82db1c8a388471980d3046a) (q (ReplayFast.packedGroup 6 0x4a5419586130d7e1b2c93282f6834f09540088769035e3872001c25501ea1d9c7188465034e4ebc0f4800307e638d436e86c501621202718c2550ece387471782cd010a0b6c14c829503d2350e117829b23dd095607a8e3b01ea07a403d80591a86392416880a90f8a22dc41f87c31192213472081350ed2391c9a08e2704aa38c41fc82372706390a723ce491c820cd423187f49a8703d4720876708ca350c16e86c50dba391a6a1c0f503d201ec02c8e7f01521f0c46487e31c7603d40f48e41002201ec0d38e27268609540c783f901e203cc6a152e986ce0ccc5bd41af84ea06ba8f7c07b00b202a43e288b70ffe004413a923104ba0cac9324e7d8d36345219ac3351c9135063b987750ece350212ac07b00b203d416480a90f8623243f187c1118e1eac13d801126860952001c07b00b202a43e288b70ffe1f0c46487e30f82231c40b87ab00221d9c7078275277e01bc309800100061afc0c7825d0d960ddc17b4c338d3630ca72cce4509a636ba68dc7690ece346c3538d169c631e147244d478c264bb26a1cdaf1c86054c6cb41af86ce2afa07ac13505c206bc16a80f508a6350c6be83ee9a87114c16a8455181e37f430c8798981f4aec73340f583d203d40d782d505c227946be9370915b1da445649e5981e1ebc30ece6508ca397207ac1af05aa4d04008807b026a01643b480f50c3a48e405487c30f8a232445b884d107e279497482370b3e4aec71883ad07564c149d249e580f601640d7934105aa03d430e92390152019400881350ed239f4456c36713061e1406380e91ced03d60d7934100f6016407a80f7247202a43e188c9109a03dc0d79341002201ec8f7823708c6119c9d193051ccd03de23584651ce503d60d7934100220164456923900f6016405487c3119220243f180b3035e0b5403280110ed21d9c73e836718624ddc0c7818d0f0a1e0c72c800d01ee03d46a38e770b3a0a140c383750cfa19844f248ad80f61da43b3846908ca399c6a188ad1c5d4dc69a080110ed21d9c73292bb1c560d9c61893598cbe396a974c7c5116e20fc3e188c9109a1f8c0d79341002201ec09a80590ed208dc2d184c725760fa4718800f25d108de008807b1d0238cc11b8e6b260b0eac9ac52758ed230ac2c08c22a4df134c09c51efa68238cc2338e318f8a22dc41f93411c6238b273ec78526f922b61b382c9186202a432c86610f061f0c46487e3101206340c78569001a03dc07a88ad050939c693a80a893cb15a48da46198ece0b5c98241af835e114c35483ef8ed2114c3b392b90f3106be0f4807b00b206bc30c86a9233a02a43e288b7107e0fbc3fa8e19035e18640f4807b00b21aa48ce80a90f8a22dc41f83ef0fea4dc21f7c769026a168c263859f00b239dc73285b71cfa0fba30cc0110ed21c54386876701720314231846b08ce4e8c6078e1d1cce18d430d8d15185e197c1bc869b272e321468b861786020a520d7c6191ce24ee40f4807b00b21864738919d0152467400881350ed21c5438687670c6a09fc0d7861b13ca345461783670f0a1a6c71993bd1a2d06be3e188c910121f8c0f4801100f61da43b38e811a8e39dc9be80e906ce08d4618818d031e0a14617878323de03c407b80f505360dd433e8617236a368c0d7926f1b1139c616b861c8c3318648ce8e7104fd4a5e739928b8f0a39da738c7150e1a18d49dc81e900f6016405487c5116e1ffc06280b900221da43b38e710c3630bc1b383830f0a38cc94b82649ce307a403d805901521f0c46488090fc600443b487671d02351c73b937d08c2061c1b38235186206340c782850cb219843c1856901ee03d44564619818a07a4008807b026a016423484651cce39cc70e8e5d07560b3405487c30f8a232445b87e3107e186494583eb07e236d41fc84c7276a39c230cc7670c26186436053c5907a4f0e464884ca783021416980c684ab09540c753bd85a64ef29dfc05901521f0446387ab00de000c4a453bd8ece021414a93bb8606031a9dac15927694ee671087851c494ede70782631ae90fbe1f483ef074a0eac70f92b11cdd4ed605f87190e1a4ed40a5815f06814ed60f480c5017201ec3b3802d01da03e414c818f03160d9c32e53b38fda08329d8c0a924ee04e29d7c7150e1a1d9c15e86c50d9218c436e8e1d058239023fac45d0ed204d42d184c70b3e01643fa83a50756387c95883ad07dd387e3b48767010e110a3fac45d0ed204d42d184c70b3e01641f483f107f2186c3fa4c49803e1a84626443f9bd64c9c6d9401fa5463122008c01f0ed20044068843f1c3d4ea619993a78cbe2e0a607c4631cb910fe00f801101a2032c9d4808101a646dc73d8367019204d43b48767181e4eb421f93a6a75b019416a80c6981f007c2338c0ea7531da46c191c11ae14e9e3b487150e1a1d9c3548635065a47046f58df71bbe197c154432d9cce39dc32f832ca36f1da46f191c11c8139ee3b48e63238237841318d709cc7360c1318e2e9cab38dc1318d88981f004406580d301a2028c00f80590eee1da43b3871708c64e8c7338e411bda360c1d582631c5e0d9c32f823b119220f472a83eb07d2303c35084c71cea31342cc86490b76313c73884cd09de36d460e814d097d39563b38069158908ee3f1880904750cb638a870d0ece0cb470e4011803e1da43b393a10021) (ReplayFast.packedGroup 6 0x2fc05c827f04aa0b5c09a80590ed2060c6e6807d059248cc0cf80a91b6203b43e288b70fb204dc21883331c3118661c192c08c2b0b241668e0e80d309fc12a82d7000604d43bb876900d211be6e88261810649440cf802101f611bc0634255800604d406880cb1bda360c9308dd080d3000c235801108d2114c05f80b904aa0b2403e805901521f1445b87d904c201a4218c003026a01643b48dcd2466067c6d8802d01da04dc195931680d3000c09a80590ed201a46e78e6b2466067c6d980ed24dd098612a807d0592000c235801108a6016405487c311921e6c23480b904c201f40019329026a01643b48dcd1c32396c0cf8235086203b407d8013006e366a130c00308d600442348453017204d43b480691b9e39ac70d9233033e36cc076833304c1095613f832f04a911be06d80e503b5109e1f48381a4b61eaa13fc4650c31095635482d7017211a403481a68307000c09a87690ece37340c18e2a834f000c09a87690ece373c7168183a512067a034c003085a4ca2008c1ed03e236e49198dd68007000c06980d1030609fc09a80110006034c0658183034e0e0416a8dfd04aa03243b4876706ce30c44c193ad08c648a409a80110006034c0658183034e03241c0876913064eb423180d11bee3a0455f8463000600443b4806918124c4c237927487031da4008825506ce060c38a870d0c6a30bc55f81830ed200443b38c310d4e389400180d11bee1c6438682591ca22dec19ac1570691095600180d30306034412a827fa36e0cd212ac0030196060c0688e7b1bf6000c06593b701a239ec0c18e550022000c06980cb0306069c3b487150e1a1d9c31a827f0c36345434d87850c2a346a0d3c7690ece390473b8e6306ce1e146188e730cbe399c2338c0e8307000c069818308ca186471d818308ca186400180d3026a069c1b3800301a603446f191b700221da471c931302ae396461141838006032c06980c9002204d43b48e411b06398c16b836701022604063846b01ee2afc00180d11bda00443bb87690ee601a4604931324ea148c2e8400380060e0207ac39117ed000e12a8003103603d416e876704ae00443b48367267a109c61840f58306206c3fa825501ea00443b4877306ce1e948e083a117ee0e446f447a58f4a1da4008825506ce1fd47108275157d1e9600187f525ba09d412a836700221da455f418390361fd412a800308b6115407a801106ce1e949c681828f4b09ec3b487751cd61e9415b8d85109b0a7c58f481b9cba000c22a845b1cce4e3473947f581ea1fd471d4819a4ca4a0a3fac00301ea115422d8e3d271a391212ac25507011efe1c8928287df1da43b98e371d02021498f91c11c4a0e846fb827507222b3a1c0c3ef00050bc69428e4884ab000c0d78e2b08b638049c68e32835f0b1c97941a79c82389c16d87be80070954008807b00b207a416180a90f8623243f18809034e06bc00189e5058607a403d87690ece0d9c618818f001a0a1414e92bb26b2383211bc0872699000e0d781a703d201ec02c825501ea000c9a082c301521f1445b883f0f86232442688090fc6004409a87690ece0d9c618818f001e0034142829d05e20e0470687850d4e08dc1f884c70b450e06231937b046d0bc63b4876718621dcc3ba86f9186639da0d7c003268238a471581af00064d0471781a703d201ec02c825501ea0b0c05487c311921f8c0088181026a1da43b982f124ca4a0c1d091c102ae206a178d34100f61da41958339101a36b42d180f3271506be00193411c5e069c71b81e900f6016412a82c301521f0c464884d08c606ba0d3c1e900f6016412a8003058602a43e188c910121f8c0d382dd00ca004403d81350ed21d9c1b38983031e0034142829f053a381c23286c9018e18a406e8d86834f0b749a087671c5e11949b9400383d2095403d80590006467405487c10f86231c46487ab0fc6069c178801113ca1da43b3836718624aec1c092c51c490e060f4807b00220d9c0c7800100b209d403542f1834e38640d381e900f60164001919d01521f04463881704aa004413a82f1049e39943b487670d4e1a84618837905ed0bc60d38e2a849f021405487c1118e205c3b38e7112920cac1179265052e0a6c17841a783d201ec02c8003233a02a43e188c910121f8c3e088c70f56095407a8011034e093c1b3870d0e2a18d407a801100f61da43b38c311306063c0c68c2f001a03c40d086a7050a368c40c829b053e014c6c480dd0125093e00181e900f601648ce80a90f8a22dc41f82551a863894707824f0fea0e02127c0c5049d350e00880f50006069c38687150c6a07a403d8059233a02a43e288b70ffe1f04463881704aa04d43b382751a86364c04287bf0162391c365922f05ee0a6c9328297065608bc12e4e478e1a1c5431a80110ed21d9c723861b1cfa346a723c01101ea069c03d805901521f0446387ab10323a0c718c4050901364e3b48e3725a6186c1c18c2e9a87004407a8003034e07a403d8059233a02a43e188c9109a09543b380b9018a118c6c982991a860a526c9ce37035f1e1411b41a78e1a1c5431a87690ee61dd43b38e1d0df239dc30d8e7d1a2d000e0f48003034e0b2412a801100f6016405487c311921f8c40481af06ce063c0068d93050906be3e288b70ffe1f04463881708ca01643b38275246a))) (q (ReplayFast.packedGroup 6 0x38b46ce807d006e02a43e088c70f5601b41d68d1b0b3d18663b48083026a067c07692332472000c994805900fe10fc05487c5116e1f6468d931b0b4514c61c88206870f18743b48083026a067c07692330f32000c9948059070e01fc05487c5116e1f6421f85310cbe37cc09c453180b249bc719443f8fea36f21c3c0591c5a36cc735807d09a64ec20d3ce3d1c4e197c724418380e201a4001919d030648cc0d380111a36303a0d3c06900e246740c18769010604d40cf80ed005a1c34919883b0e2e069c1c28071233a01a40c18083246620ec3b48135033e00b407681a70f32016430c80a90f8a22dc3ec8ab100e201a48ce8183246618643b48083026a067c076883b0f320e1c21f92eb053614c230cc7170e1a139c38a863500fe39bc6d98e6b2562134c4ee453184ea1c3438a863500b23454918922f0c364a8c1bb8e70887f38f49b38daf1cb201fc96043878306020c919883b0ed204d40cf802d01da069c3cc8059087e203430c8e3d00fa08d49589356834f1d9c06282991865060e38687150c6a1e6400187690ee61dd46ed861d1b9e370c30d818303c600446df91c10df20e1c00f418380fe000c6e380d31ae6060a038c069000604d43b481a700e236240328d4105ba37340419251033e031c07d85309b1301a40d38071130248cc41d8e7f1c7638646078d87a6a236c2298c7771b0d14b60f6924885ef14c429691b480e3069c03481350eee1da4038808324a2067c01080fb05ee350416e80c71b0f039c06e81da85ef069c0389233181e01a441d87190e1a39fc1a482f705b610fc71e8d819c364d446d94c0f800604d43b4870d0e2e07b40f180111b4e168c2cf85bb09c520ee09a80d101a64a1c99d443f8756115403f8e7f0ed2020c09a819f01da48cc02c80a90f821f0c3e288c7119222dc3d5879b0fb21ffc21f883b156336ac95f813890771da40418135033e03ec076923300b208d400980371b2e362c13a8333246910fe3b48083026a067c07d8e271b2a4acc70742f78ed2020c09a819f004200b491987150e1a1d9c38b86c90d8a031c14c86130c62032436e82f7070b168c6c0859e85ef39fc001870d0e2e004427382f71c7a386c6d98e6b04ea134c1998ab085ef016403f84551c5e38749b58e4080e3069c00187671b9e01c416e86c904c318a46ec40718756115403480031b8e034c09a87691b8609d4130859f00e2374c2db8dd080e31da409a85a3098e01641fc83e91076231c3d5807084c3000c6e1827504c20b6c6e2823508aa01fc16180d300b21d9c00880a912921f043e28613118e22dc35f88170ffe1b2c40082f684c3000c38a870d0ece1b2436286310dba37420d3c0c501721da409a8261033e00b423280bf034e09ac3148e7484ab0b241618e26834f03143b380b90ed204d40348261033e00b414c80fb01da48cc001846b0022119412a845300b239fc0d3807d01521f0446387ab04aa38746cf92b31c81098600184651ba101a603481350ed21d9c21f838526820b5413092b90c390e1621f8003026a1da43b38385181e021c2218dcd005e067a607c38500d2467421f8003265204d44c0826105a639949ac92331c5a36b40f688438ed2020c09a819f01da48cc001932900b201fc22c865f1c1e36b419981370fb622943e380a901a2032c6f092611aed186600180110ed2020c09a819f01da48cc02c8e371d02303c03e93870fb622943e3861901510e1621f87690ece4ae421f8769026a0e142d184c70b3e01a48ce870d0e2e210c9198d818a1e138a6a1c65f1c5d210e3cc800300b2376c6e18dcf0c360eac1f88dc1108608c413988771006097a1c2c069087e000c09a87690ece350c0438443005e48841c24d4380d2467421f8003265204d43cc843104c20b4c406807d245234563b48083026a067c0769233000600446de8df31c4a0ccc960861981a2032c30c42618eee1da4130461d80064db221fc06900064ca409a80c51a36004468a9341247210fc6a1861c887f031405f8069268236049198769017204d40cf802d04d603b492881a11a36114c38c87150e1a18ac98b832b068610fc6fe82551ce636d471784d300fa4b0221fc0b3018a000c994846d0dde4734187838b1b0e362432f843e9b1336f49938df69b0f36b49938de09b03000c99481351ba2376c6fe92e49a2b000c68d80c501724ca409a87690ece345430e8dcd033e00b414c8d439c56197c72d8dfd1cb9346e06280b900064ca409a87690ece118c9d184671ba2399c0cf865f005a0a647174d1580d2031409a8d151bfa4a5a68ac003002201a48ce80c501724ca409a87690ece3454919819f005a03b414c8c3301a2032c40686190cbe37ac9308d809a2b114c06280b900064ca43b38ddb1b86373c972807f04c60a646e08d6f045e032c9ce4c3388a6000c9948059034e01f405487c5116e1f64607865f1c361e946d94c0f80b236f43d28e24834f114c06280b900b2069c7078dad00fe0ccc054927725a126060018dcc903707b46de8db30feb197c6d647a5866604da30ccdf724c23622237ce370c36383a218c003070b376c0c1c7851bad01a613f82d7000604d43bb876908de01a413f8255000604d43b4870d0e2e02e4229846908d600440c18dd101ee399c919819f00fe36d427380ed09a6308c1c286188307000c235801108a6) (q (ReplayFast.packedGroup 6 0xfbe0fe8e16803f004406186a90e1a1c6400f83490c390aa619982a906ce36b21afc76706be0e1e1b393a686c7000c6ab836707dd007e00880c30d521c64386877303ea07f41c6815b06820e7c40c85331ce5004600883631bb6370c6e787190e2a1c3431a8dcd0c36007c1a48da5066611ba008c36300221d9c04282d30532008c38c870d003e0d241c384311cce187638687150c6a39dc30e86cd9c3a0ccc6da461d88de187470e446f8ed21d9c2378bcc8c3b186c72e446f885a2f921c3c363155a00443b3808505a60a64011836308de038438687150c6a031c23683ad0e2e007c27387190692006c30c807100ea46a41c183868c331c3438a86351c461c5c38684e70ed218645e68bbd257a37cc73246198ece14cc29a852f1d02351495e8be51702196c32a861586ca0d843c091b488df04d4218838c803f00443b3808505a60a64011801f086204d40ad8e4c886303a423180c6803f0d8c0088767010a0b4c14c801f071b000c6b483858f0a35921b1c27f1ba209fc3b38011010a0b4c14c86cd026a007c73387170d9a1c34273871906921aa4059827f0ece021416982990046006c6da8e730a6601d41b183331c390d8e3b48bbd09a6132c2c08e5f0a462f220c1cda90f75007e01680230e321c3438b815b0682060c0a54011803e00440f4936c802307a43668010827b21dc3ee813c80e314cc6d083331c41007e38680710e2a18d41b1936d0e32007c1a48367070a386c6d98e6f25620ccc5c0438586c601c49b687190e1a007c1a4838d070a118c21843858ed21c3438b8384888728a41be8a3e884b10945bd42a98ece0ccc6d88dbd087e0aa2218c3670ed21d9c2218c3116f6197c2188e2488870d9c2128e1d08630ccc6d88dbd087e186c41644258ece10b45c143ef80061d9c6aa8d4d275235a21c6c25700c20e321b1c07126da1c64386801f069238b47078dad06660d7e71b8d3d0ed21c5438687671c5618d42378b81179a2f941b283610a6a14bc3c082f78cb619548da40718e321c3400f834900e2373c6e28dc31b4a0ccc99086610cb234dc3b4870d0e2e1b346e684e71bae134c5bc8bbd01ef1e0c1af836305ed01c600f80710e321c341a486cd04ae1c5c38686cd09ce1aa413f836701ee10946d083ef1c36396c735833309a62de2212c81904520e1a1f7c7170e1a139c6d085331c4239841998b79099a05bc73c40f78e2e1c3427387770ee6175c1c380f71ccd0e1e3b48b7b24ea38841998db881ef14cc07b42578e321c341a480030ed235546a691bd25d101c638c870d069238b47078dad066636b43b4870d0e2e1b3471584e71c66134c2998bbc803f01c412b936d084a0e1c0aa83870e1a1c5431a80630ed20d9c1f78e1b1cb639bc30d8785003e263473588d90b462ff41be814517010fbe1b3870d0e2a18d407080630eee1da43b98767071a167c2d184db0bb60eb4741865f188e4af4711438d86ce0fbc32f878507190fbe38687150c6a038474083ef075a39da213c65f1891109612b806300e20e1c2128463065b0d9c1968e5c884b02cc38a870d0c6a11b41d68aad07de3a041b3865f07190fbe3c28e82875b1bbc209864d244a01d21c3c0030e2a1c343b38d551abe35a41b3865f0c6a0aa46ae425784ae0554178c27f0269095e13f8dd104ae1aa2163c15b1c9d095e13f807108d6399c07b8367026a1dcc3bb85d70e1a1c5c29992750307057426e413580063582038c0031aae055471680711c6e1164707805d0006355c070861524e61ddc6f08135030602a40668d770102012494f8094830738dc22c8e0f00ba1da43e288b7107e20342d18e2b098e0eac23783f0826b38dc3c28d7f1c6501c613f8e2e80df392c034c5331c9d00162358d40800701a400187690ece01c404380052682095412b806f1c160042037c7670ed2021c001813500de39946e6819f005e110c23387ae80df1d9c3b48087026a01bc0c1819f005e11020c1c003026a01643b48dc71b4a49cc6ed80d308ba02a43e288b7107e0b1c70f83a5075e372c1fb83e9098e134c2d18dd680df000c02c92331b8e49cc6ed80d308ba02a43e088c70f560b1c70f83af1cad00163b4807100d2000c09a8059000a027c053801108ce168c70f8c0f098e0e941d7923309b6372c6e38dcd1b86109401d8275084e01ba002c0691cfe000c0028e3b1b9a386406992331b0d001603480711cfe060c3b38769010e04d4002819f005e110c2308467252d001673f8183000601646ed8dc71b864ab422e80d304ea0b1c70f83af1b960fdc9df80050012097a163c4670861060e3b38003026a016423482c71c3e00bc1d792211b96371c6e68dc31b8a00ec1fb80d304ea01bc3d588c70ff64a543098dd10d7e1b746ec40718306396c03882f10306000c99493411cca197c71542f18306260491982f103da36c2178c06900e2060c8ce8981107648cc1788d811c750bc6038919d00d2060c4c092330e321c341a4800326520e1c13d83ad05e2115c22c842f07de39da1d6d2eb00fe1da40418135033e03b441d923300b202a43e087c5118e22dc3d587d9075a18649cc922700d5186603f80590536000c9948275246210b493243ad80b236bc3d28e10870f210c732418380e201a4001932903064d0430e92331076206c30e8769010604d40cf80fb24721e6402c83870c32) (ReplayFast.packedGroup 6 0x1dcc1d08deb04060aa4736420b8ece007c06180c10d8a1b2405780bb0e2a1c3411a81f503ee082c142835f04ad0a1605780bb0006355c1548e3484170044105861904ae185c30e42358ece007c06180c10d8a1b2405780bb00221c6438a870d0ee60e8407a81fd069208d41428367058e0d7e1548630858f000c6aa8d591aa235341c8833316e50aa60248340850b030c3b380c10d8a38bc36e8e34846b1dcc00883a10e321c3400f80c30ece030436486c501ea07f41a488190c2639fc0f4807b0eee1dd415b81d705521b7471a8367058e08d4132cddf1b3235d211ac05d046a0a141af8264850b08d402e88030ffe21dc45b87c910160a2c142842f053e4b6c05442c78e321c341a48e111bc64d9c1d68d7a81eb1dcc00883a101ea0b1c71085330f050d0631f8074803f0044001801f1abe0d04366c16d1c950d0671683670006357c0308e3d0eee1da43b983a11bd60e4410180d700920ba4235859f0b46143c2ed80750e2a1c343b3841308ea1b32174c76917ee1ddc3b98e6b0b0a15f45fa92f917f1080e7168e3d0eea48aa00fc011003e080c17487fb06821da48e08533101b05b472748018ee605b41ce47fb8ed24704008800304ae46f40ab818c8c330d9c0088e7f03d201ec3b487750ece0adc3fd8619053e033c58f892f164e14cc2178e21015208d440747fb80061da48de884d1a91185e3b491c105db000c6ac86171c890ba63b491c1041738cc299818d000605b46ab4203803e11940088e7f03d201ec3b487730ece0e841018e0f1c22377c1b3839101aa25b45ff8bf7085e14cc0548e210f82167c46385a52765080e3b980110742007c2328e7f00f61da402e82c70b3e168c2d284c70f4a03741058367046a080c41d87fb101a277440e884305d20bb4142880b116e1ffc40049dd88aa37a240ec23506ce01740f4807b0152161c3e1881d1b4d20363b38391101920ee00187690ece3544416c39117fe10b45fb42038022007c02e82c71cfe1dcc1d084650ed2168c2cf85a50f4a082c1b380dd098e000c6ac8de30ff620ec4168843040638e49b1815b1b5d260615a809690871d9c406483b88aa38ea416c0031ab208d41b3805d03d201ec05485870f8636bc40ec8c910120a1440dc29b2541082e3b484650b3e16942d18773074239fc3b38e271bc20e4406a87fb041620362168bfe8ff71c643868819028a0d22105c1e900f6061410587f3114a1f1c97980a88f4b131c02e81e900f61ddc3ba8767056e075c3fa8367046a1fec3d2880d1ae20a7c0678b27050a10bc92c480d901a0d9c3d2877703ae1d9c1c880d5245a2ffc51f829f085e35ac2c3814f1ad920360018d511b3235223fdc367098e1da43b38de31af603340d28a4f148e28fc217837d0b0e28a40a28dae8feb07a403d87690ece389c6bb8de1034a033c1c8820b14c6296c3f9842f261513463e380a8858f01743b98011074239fc0f4807b0ece03d423784d106ce1f743c185331be20e4406a8bff085e02a43e388a5105e499c16380708f071dcc1d087190e1a1e0a3eec7190e1a39143dfc5330f0706343c1881889a302243b983a10e321c347138de109a21ebe3df818d0f07056c1a4446f8eee1dd415b81d708de0d9c3c187a50a6637c46cc8d848f4b1da45fb8b1f07220a7c6b847838ed2378c6bd8e45034a14cc523446f8ed2389c6bb8de11c6606941c8853314b503d600187691aae35646a891bd06ce03d200fc135003e11bc0b68e1488df007c7078367002238443bb87690ee60e846ef839117ee14cc2378e20803f04d400f816d1c991b3631886be8d530a7c593842d163d18763b48775056e38bc1b386191c8239cc14f8533163d18666c286178a660d060b6818d8e321c343b98341073a206200fc011026a39fc3bb87690ee6007c0c6846f88d6098e2cf85a30a1e176a0c6c0d700ba07a403d8e2f06ce08d421287c311921f8c404828505364a9413181a1031a06240798da0884b39046f68e7301aa4da2131c0d72541007e3b9801107421ddc3b487190e1a075c00f846b0b3e168c2ed84db06920aa200fc775056e1ddc3b487730bae38bc1b38e730a66291c6158bf7163e022c1028d7080231d9c00880b50182007c6e7881d26da098c14c8d6f0036000c6a784451b96470c6e843ef8cbe4d7a1d6c1a514510d8e9c48aae827b0ccc07982cd00ba1da41b3823516f609942c2813d10050d7e1998dba855338bc1b386cd0ed210920c1c16703a9007e386801101861aa438a8635018202d438c876707de007c00880c30d521c3438a8635253201ec05780c1017602d43bb87190ece11bc1a4861703ee1864154827b04c60a5414c81d7053608bc1af83631c3236ac6ef93b71bf20eac07981a5007e0334009818301190d8e00183331a9a0eb46dd435f80060d7c6aa83ad1c450d7e1b1835f075a4af21b1c76917022f340c28a3886bf000c6ae8d491aa2186c0d28a3885531c3438a863506c60d7c1d682a91c45186638687150c6a000c6b483ad1d05185e38c870d08de0d2400f801101861aa438a8635015e02ec1c681ff075a18640388215103111be386801101861aa438c877303ea07f41c6815b06820e7c0348818803f1c3400880c30d521c5431a80c1016a1c643b3801f07df386c73792b107de0d246d9833317022f941b383790d3638b45ca861717cd))))) (q (q (q (ReplayFast.packedGroup 6 0x4c843b98767074236fc0f1839101aa0a14034936d1bb6021422c80a90f82231c40b82c724624e4414d8699052e08bc4a440699b8601a422a8dcc80d303540f1805d00fe02a43e288b7107e01a406a81e300ba02a43e388a5105e1f04463881707221d9c9c882f505360aa46e2808523650aa66ec80031a9e01849908283053e0e246008d6f04b2035c1548bfc80d311ac3b487670d961b1435f80c10c26168c0348dcc850b004400f8dc31cfe371c6df80d51b9e01fc0f1805d1bae4ce405487c1118e205c0018d4f1ba20b1c9c886cb05be4db404282851bb10b7e02e876708ca1b1435f82db0c264d92163c2711b81060e0c192a4850b038c03087750ece104c03a801b00920aec14b426585b61b2212bc59f031b16640fe84e280d3131c949401f8ed201a400f91c1031a3932127cc0107062e620c6c0690ed2007c8e0818c847b470409a423986f22e120d7c76706ce0fba0c6c16d0269007e034801f000606ba00fc01f00d20044001818d101a35920c6c7190e1a14cc0c68335103101c60018384803f1dcc008839d00d2007c0b6838c80d3007c0088e7f03d201ec38c870d0ee61d9c1d08069016a03040388e1b1c7a39bc6f5805d072203540c38e6b03fa0d246d992f506662dcc1b386ad0d3638b49a282f480e301a406080b50ee600441d0801f0e321c343b380710af207f41a48239052a093c6ef8d391bc637dc6d38ddd066609c49c4823c849f0a6c38c870d0692206473f81e900f6093c1c880d525ea10bc12b82851b56016c1324285a5ea0174132c69b05e9095e7128e0d00ba09c4918424f8e321c341a488190a6a384469f8e4926ce08f41c791b925dd08f640c852f0a6a093c97a42398e321c341a48773074239fc3b38239047a377c6f08df71b4e0ccc1c3423d903214bc29a81e900f60e4406a92f5085e10fc02d80a90f8e2294417823d0cbe196c32a8d3d1c1e0ccc2c38b730e664c7211ec1e91c4a38dc199926684731d9c0d3934326bd01c63b980110742000c03887dd1ab103d63b4876717ee2ffc299865f1d0101a6008801f1cfe07a403d876900d2386c71e8e6f1bd601741c880d501ea061c73582390b3e082c3f988a50f8e4b5c054423988a608f207ace3d1bd60e440018d5f00c239bc3b983a10eea1d9c16f8e2d04060d9c04080d717fe0ba4063869b08c61be460040698022007c3b4806901ea01c411c8de504ae167c2d180031aa2143c386871702b6138a12bc4631bd9093e32d86550c2a2dca11cce7f03d201ec3b4839101aa08e471292c3049e167c10587f3114a1f1c94c80a8849f118c70e423981aa0e440f4807b0ed2017411c845901521f0446387ed047a082c2cf423d80ba02143b380c508c60a5414d923104e2381a11cc05d01aa0e440f4807b0ed24e8c2cf820b0fe622943e380a908aa3992105c5a5041901c63b980110742007c1c68239041601c471042398ee60e8438c870d0f7e37c2105c77307421c64386820b0f5e07a403d80d500ba39fc22c80a90f8a22dc41f8773074201c41c8852f0a6a351422c805d0e2a1c343b386351cc20eac30d83f117fa3274399836506c20bda105c7190e1a3a0429987ae81eb1dcc1d080030ed235640388e4501ea167c2d1850f0e1a1c5c27180031ab2056c71c40f588c63902038c7190e1a1efa034c77300220e8400f82df00d203d403880610416020406b80c708c60cb471742358536025a105c011003e1dcc1d080690eee1dd415b81d70416099407a877300220e8473f8769046a118c2cf85a30b4a1e9211ac011003e1dcc1d080690eee075c196820b8eea0adc73f87690ece38dc69e8e0f1bc235dc02e8391034a1fd452d8a19147e298c2ab85350cfa0db41b28781047101c600187671ad2355c6a8865f06ce08f2034ce7f0ed21d9c0d38e111c4e4d0c724898f18622ffc1be823b11921ff496a8e3a803f000c038801f00d206be3668d5e803f1dd40088767003e021416d829505320aec03880d9045e008c73f87190e2a1c3406181f50d921b141a48613046a0d7c0fb81f5000635548de8d65259a353402e926504be03cc199932280d31dd40088767003e021416d829505320aec03880d9004609ec73f81e900f606bc063846508d64a64176820b02da01a40c6420b85b61d9c04282950536000c6aa91bd24e24b341278d47245d01c600f82db0ece021414a829b04f6004473f81e900f601c470d8e3d1c0a37ac02e8271072203540d7923080e300443b3801f010a0b6c14c822f0046006c38a870d00e202bc06186c90d8a08d410580031aaa354495b92cd00ba0e449cf42358046006c00187150e1a3564105c3410c6101c63ba8767010a0b6c14a8299057608bc011829b04f639fc0f4807b000606bc038846b018e035c11a8d5880e339fc0f4807b041608d406b80c708ca4a6470e807b03d239fc21287c5116e1ffc3b983a10e321c3412b8349103214cc0388e0904e2097212bc07b03d239fc21287c5116e1ffc3e088c7102e1d9c12b86130d821b2c142853302b60632142cdf11c120354138939084af097c138815b1bfd08d60018d551aa24adc966805d072248c2105c0031ab2035c09ec0c708ca390200fc1e900221c643868767003e030406186c90c26082c70d8e2d046a07d40fb83491b6604f473542358006357c3b380c301821b1436480af0176) (q (ReplayFast.packedGroup 6 0xadc3548d48830f007c38c870d031a0274038815502da0d0c7288187035f06bc72541878022007c0c6934100e21dd40c382b9009203940c7c081043a02520c3c0e505aa019438c870d06160c1c0c783950036061c98b407180061da46b4823d00e1063e1ca80e505aa019438c870d02aa0d0c10a931704de00a41a086b927590636008801f0306063c024816d0319063e0b680f501ca0b549a080650e321c343ba82b90616063400d8017262e09ac1a186b903ea031a0c6c71501ea1dd4305827f01ca01943bb87190e1a1c5c0aa8075068605bc0b09317097e105c01883dc830f05541a141838006359c07ac2d50ece18a49ae409d8022007c00193411aae05b4714401f8ee6007c1d080112682019400187750ece02746af8e3d1bd638b4101839106ce012406b8bff05d203d4737869b0d4e30045fe83410de903d602480650ece0b742358d41031a1b1204ec011003e1dcc1d0809d030603d40c38367031e082c040809d06ce063c07193410eea2602105d34108de118c9a0836701c6019438a870d0ece01d40c684130c56109c3ba82b71c9237dc95a922c830f1dcc1d0934104aa38dc9a08e271bc20e443c28e3308c6035422c80e303d249cc03287690e1a1c5c715805f01521f0446387ed030e012410585990b3e07f4271841100e9061e22c927303d2389c6f080d500be02a43e288b7107e0eac1c887851c661ddc3b4876703ae35dc3fa81a50b4a298c2cc86a7098e0fc207ac011003e1dcc1d0809d2682060c7178367031e03d40c387770ed21dcc05780b304c5061e9a08773074238bc07a80650eee1da4386871700ea061c2ed859909c6056c0a281af1ca1061e3b485230a26166207ace2f25160d9c7228df1072203d20c1c011003e1dcc1d0809d268201943b382dd0306119436286dd030e38d41b3818d031f1da43b3804b00924a446b58a47085a293a0c6c0e30ed21c3438b8075082211d412b41878ece0b7423286c50d96038c0f4877307424d0412a927300ca11bc0448081018e07fc0a088190a661e8c6f88e6127360e4406a805f10360bd20c1c011003e1dcc1d0809d26821dd46a080b9016611ac2378049130102769a080030ed21d9c6ab8d591aa20d9c416401f813a0044001801f1abe060c11d86ef1cd9060e733801f813a007c00882d500ca1da438a870d0e2e060c07081870512063c11d86ef0c5609ac00d802900ea10c42088475031908ee07082d526821dcc3ba830f06160e7c14282b8831f0d9c05180e1268248e416a80650eee1da438687730eea1d9c38b818f0d961bcc73b865f186208ec464882b11460aa435881af0c2609ac00d8075082a176c90a8598851303849a080651bc203347178d77009201d42098e34830f00449a09273003e02740c180e103d248e416a80650e2a1c341448799030e0d9c16387c30f8e23244528809105e4c6400d822f00ea4ccc209829b0c564dfa0c3d341247210ac3778186851300449a09273003e02740c181e924721dcc3ba832f06ce063c3798289058f1d9c3cc80a900be263c32f8e6485130d9c07082d50f861f1c46488a5101220bc154830705360a2499982330cbe3832154c36701c207a416a806507160c04933937f06560d0400d9316831f038416a87770ed21c343b98717061e0e7c0ad81730bb6138c2cc418781c20b549a08773061e061c1cf87f3114a1f1c054815b00b636b20c3d3411bc2038416a830f07164c2432e820683074d0416a806500061da43b38d691aae197c1b38991186208ec464883d026a10c40fe8d4d1aba116400183ab03061bbc6b341838ece263c0018769189a1a841f583f107e613348e285b71ac5027600882d50ece007c23586c50dbe39b400882d50ece007c23586c50dbe09fc34b934124e602740708183060e10ac1b38187031e4e14164829b04fe0b1c07082d50ece1b2430982e100ca0b7c6be8e0700920eac119807526660fcc408884507d5063e1b382c905360b1c0f480a90f8623243f1880905124ccc006842d031d061e235805b00be23ac6d881fd2759060e13f8011058e4d04939876705aa007c23586c50dbe1b24309809d0d2e1c543b9877507160e7c180860b08560d9c1548187030637b416fc0cd1b05060e070877703050b1e22a8e5c830f061c9c242a980be24444c4892f0496380a0c3c2c901c207a403280a90f821f0c3e287c7118e232445b88a50fda1f8c404883f105e1a94933832b262e006c0148075275a0fcc10383eb1b1902760018d66803f007c735818704fe399a00fc1e900220b549a09273003e48e41c680e105520c1c187829b252e0bb417b82df013a0b1c7408e330cbe0d9c0d7828906560ce4405934f1b710b1e17b82d500ca1c3438b853310320ce40ff82c7115a0d9c23984e724e90bde72787851ca10bb622b84591d010b7e9a0923903d249cc3b382df1d0238cc32f8367131e496414442dfa68248e40f482d524e60194299881906560ce40ff82c70f0a22b46de92e113c90b1e9a093788553038416a934100ca1c5438687730eea0e7c94b828505720c2c377862b06a209ba142c0e105aa019438a870d009201d41a884130c5609ba00fc01104fe04d472687730eee175c9a0870d0e2e39cc71783670a6649d40b984dc8023004400f80699b92000c0b68d4e8023007c6e1805d1b9e01fc0088e7f1b8e) (ReplayFast.packedGroup 6 0xe3e46487f6871b235c3b8438991aa1dc21c3c8cd0ee10e16465877086cb234c3b8435f91a21dc21a0c8b10e15004e3cf8012866b1e74009432f8f36004a196c7970025060e068805903050bde079805b24c505b60ef816c85eb019498b42f18f1247f2176c0870875026e040809a812f020404b426980ca09a2174c08708790b7e0438440858f1d9c336426d80ca09b2135c06504d509be032826e8533021414c4291810a0a42149c08505250a560428294855302148d84297810a0a5a144c7690a990a163b3867084ff1da42a742638ed21542130c7690a95052e031814a812b020404a40938102024a04cc0810131095e3b3866e84ab1d9c339423d8ece19aa03ac06100e906660418198832f020c0cb419d8106067211dc7690aa508d6211800484231cf4900420b800635a2101c0031ac906be0018d5e834f000c6ae419f800635520cdc0031a9906360018d4a830f000c6a44183a67e01aa0b6c07b01e2068c0c4413d8bee00ca09ac03701ef034c9a392b281eb034c95940ed810208d2054c1e900ba0ccc99a40718b7e477200fc59f0b4212642a84011918e1f82002c0711c960014008807103021c64386923306864bec3b9839d003d00fe03c80cf054e00fc046407180220014001807102da357c03f81f324a207040d092612466000c3b48d591a9a4b3c6a48d4b0586016c0f6803d01da02343dc88c90f8602a46b0845723823592076c00305360a7c9758d5680e3060c032877300220e84002923300061ddc386871701da357c71e8deb1b66059c06a839102e639a403881fb1cd6175427084cb0b4e31d2038ce69246636cc6ce80ef0006357c02d80711bd64b2c3bb92510342076c10380d70fe201d445b87d90272131c26593251cd503b600881832682095403287730742001407b807102ce05cc07a805b03da04f406080af03f601d41f9818d01da363c6f78df101de132c09a40ed8e1a48cc38b84e10ee61ddc2ea81ed030e03541c880ec831b115c9cd40ed80b601fc041876901da06740d09252830f390c72284cb0b4e31d41bc8c2481db016c03f8065005a03b4134826b0656184c09b87db114a1f1c42080a901aa4a34722413d800a00443b983a12682095407b80f503da016c038806501061ddc3b49251033e076c07680d700ea0fcc0c3813d031a04d609c87db114a1f1c42081352386379c6f483a907d106366f784c709964c946f8418780ca114c06382dd0f3104f60029251034200443b983a12682095407b80f503da016c03f813d01aa0e44929413d80ca0014038877724a2076c06b8075010600449a092330e1a1c5c721813d034e4c0472284e3264904f603282dd027903d603f8011268209540029233030e03d422a8db0830f017c6d840f780fe48cc0018d59256e35346a8805b03da0e4407b8d4b01de061c0fd8d6508ae02a43e087c5118e22dc3f687d9041a04dc09c832b0af620620c3c0032466353402d807f0ed249440d082070fe21fcc45b88a50fb21f1c09c80a9098e114c22b85a31ac903de0018d571ab234d43b4877525ce03ec6a482b724420a7c97b8b3303f62c5c32c866101ee35920c1c00524661c6438683490ee600441d080030eee1c5c0c18d5f1c3638f46f58db300e2059c19983911b3a05cc25f8e69171612a472991c31ccd060e002801124661c6438683490ee60e8440c8181085a4bea09ac07f0152390406a8dec81eb48cc6d38daf03c603541c880a90f82231c3f6820d040e36dc2d381a11b7207ec928406981de04da008c01105aa0194002923301061da438c870d00d207cc072819f005a006498b826b06860e54997830f0dde0d0409a406980224d0403280052466060438c870d0ee61dd4034839f0686066c97d93170572060c00d92e701b601d40bc84111c9901a600882d500ca00140c087150e1a0d3497d931704de006c0169221015e060c03a806904fe104c3154069800a0044032834d262e00b491081fb0e1a48cc38b818125f6060c00d80af02e613840b380310eee1dcc2eb80691bd636cc7348e6b0b4e132c5df8383184901a69a080690eee1c5c25f806500ea1c543ba80f5082e182c1ee418380224d040018d5f1aae060c32f8d6880d3350c73b4011800a004491987190e1a0d240f992510382060497d871900d20c8a04ec0031ab501a61ca816d1032000c2168d5e8023001491987190e1a0d243b98011073e01a2038c04b00e101a60c0806925f501c604187770ed24c3a037c719064d0046008871902ce0c9a034ce4b003f10b440c401183024bec04180030ece357c1788d690cbe355c1698299005a48840fd8384800b00449a0800526da007c03493411b7e078c6e282c91b8e03541c88dc71b9a017c16e93411b8a49cc6e0829d04c24b6200fc00500224d049b680f51bb1001604e8187003e004438c870d000a01c40b68155068601bc0d78e5080df0b7403287190e1a0d0c40c826f0c524b8c0374071803e00140c38800800b02741b38187003e00449a080030ed21dd46ac8071031a001455f8bf705ca0ad458f4005800646f48eb8004831b00443b9839d0406006c9a0818d01b202040018d5900ca1da43ba82dd1aa60ad414e8093163e08448ef91bc8407000c6ae82dd00ca1da4386871704d609a4314833925c635348de8d6509ce1f520c6c0031ab2357c3b487750ece))) (q (ReplayFast.packedGroup 6 0x26442be869b22a1369605b80ab0615368e3d38364916f22dc1af4da1970a12aa6cfc723112936760458f7a92ef251405a8027029636646ca8d9b132e1cbc0408083073e08a40a689871b26158c4bb8d9d1e7206ac7a74d9d837206b47d04d9b8e7e14543c687609b3325141ab837d12e5365e0d48f6092ef1c8c27e84f912ee25ec4b683cd13161a1498a4d9592e60df44a24d939f9a40bc0d48f7c9b1f0b6411f826a95c7014404b4ad995c60efc56c4d8d848a091c3904d8b88aa0eac1f893c5086536262dd85a0865b03a4241405d80ba08c41964d8781ca0e541834d8580fe115c30c4d838b4e3c926c0c127065135fe06d82af012d35f632982929af707dc0634d778cfe35226bac6031ae746b43524d7180c613924e1c3c3077a270a448c8910cc935be3688d6d8f4e23026b5c85b113135a697e85389acf0b041628fbe9acb4cdc0464d638a9e0e226b0c5bf08fd1e6e022879a8f9f0fec254806d0f9e044a6afc107243d357619787ac9ab7016c9d84d5981de06a40f3818926c204e26abc5f30e8a1c826aac0b301621b126a9c1f90202052a09dc1e124fa04ea471c54d11c621bc237869b0cc61c043c34d518a0a142c1eb431181b6025a184c31101620c226a7d1a70f0d35161ae8d449a9714948f8488f8b02223c6a54d4d94860dcc5f94d4b8ede13ac9094d498bbe17fa6a3c48b09d612b26a2c2290f1a0e7a6a1c42f110935062ef923e9a7f08a41cf4d3d8ae21dfa69cc571111134de24c82889a6b03ec0cb4d1b897a1c6c3044d15892612f2626c68b0efd31262f5860e988f1c9c2b28364909f1e243bf43df909e113a1eac3d5003a0f7a619c3650f4e1b5a607c051075e0f5a5f3c64311352f9638e860e970b152c1c44b1f8f161dfa558c73f24052abe2b68493097d2ab645d93029473216444385fd0e0a12aa4f2c493098527763228608931f0d5c19449898e8e0d0a4c0c3cd12db12442604949879a1312497c78f08ea176a488c71b0c1523ae24884be91b71d1c0a2834291af22f435248d58f1e1dfa469c5eb047923463c98223073d213e218884e919f2164466c581119721f42d448c9879a47da445c88b10fd231e39488bf8a96230c3a648b790b612b245ac8bb0e9922c63c8877e915f21f443f8859117a12b4381874c915b17bc2f68032914b10c41c2488385f64eea110c5591105084e1108213018d228e0988326914305ac0ea489b8bd6182a44ad30d0e99224e28d82f0912322f444c488f84020e7a445c8bd0e9922263c9877e9107123429e4009a53a002412f488180fe116430c48798102036406347d9840e1f64046487780a2025243ac1b1011921c62f8823c90cf15cc0ed486580760fdc1f5838100d9217e42a911707f6443242ac3f707f24442429c1f90202065a428c5f10d89213629185d98bb21dec2e9484b811a1f641044849820e065a421d1db23e208b241fc0e1009a473a09bc1ed066604da41dc4990ad6162c13047d58d1a1f5241cc5c90efd04f62fc813c906f461422d9168906b14ac2d148318102076212ec5750efd02a619980a924960972417c1cf01291e5e0278796905b1d3c1eb46f1839e1bc41ccc3990efd1bc60e7877f23921bc418780c5090520ae158809690530e5c3bf481d84620dec922825c90370c5c19048198616205e3c8839e902703a49a94811834a081a407c6ed0efd20360278096901349b492b480385ae0c1a400c2d70dbe0c2a3ffc04901291ff637784808dd31bc4374877e8ff70c1c3fcc0c508fd1fde072847f09021ba48e447f5a39211fa3f5c01501290a2e1b382c90022201c3f5800d05151fce02780948fd70d9c0f481888fd30c3c34982b88fc71b1c36285f105091f861d383e88fbb1ad406347db81f2052a3ecd2af0fdd1f562f582848fa3490408947c98d160a123e3d2c904111e7e008818a82231e7c08847c581e204423e1c0e323a91f068f480128f7f1ee406c84808f731bac372877e8f5f03740e880948f4b00c41ec47a382721e7e93687cc8f3b186492b479b8952044a3ccc13926c2062a3cbc1cb01b202523c1c4750df91e0633f83868eef036404b477190d214da3a9c0dd012d1d3e1d983b10e41024e14d80928e17068404a46cd81ce11fa1a3c75b0c9d0cfe19f8713068d01a60f080688d5f07849c746ad83c21aba354c003237901ae02c806a80db016403646018e4a18020c4c07b0311097602e825c850f01f4143418b80f6062a1f6c05f07d90fae02f83ea811b01e404643e980be0fa21f8c05f07e1097e02e825e8273016c09c413b80b604ea09bc05b026d12c639384b0895f1c9c25744ad8e4e12b2145c07d051510ce03f84328d4b1c8c3a746738e461d4a255c727095519c68d191a08c071c9430145fd8e4a17f22ffc7250bfd19be45f88b48cdb22fc448466b917e22221c3c8cf070d198646788508cbb233c4094335916e0cd232cc8b710c9187645b87d08c33231c91d432d918e0cb230bc8c711411856463884a8b0f20dc41a4553906e20a22a8c8370fd5153e44188808a9b220c438454b9106217a29ac88310a914be44187e888df22bc44d4441915e224a21fc8af10a510f64578848887722bc445434191b60d02218c8db112910be46d888e885720c443c442790ee1fe2212c8a510e91056452886687df22943f9432f91920cba1d6c8c91071) (q (ReplayFast.packedGroup 6 0x1dc0428083030a0e341c2855110d2088404584291e9a3d040df81bd0502043c08687c100d1369e0138959030a27c6040808301163d3a4b1c8bb0d49257e11483a2927b1e4c1ab8d3e92471c14194810b095d243e2a584aa8aa7159444a42a58d221dfa0ddcdbd0102020c1528553121e15d40dd490f854a27c247fc42d2331154e412855311fe157c27c872f06da1c8c4b148258102020c6d345538b4a0db43918081010614bc47a8da91b62254c2af83890a9608740eb81d30ade042c2a942a59b7a0db43918357003e158c15283830a5e254c1c68385004e15444348959030a4cc44ab88250102020c284808b1ea520962b184e9011606fc0de810b040205e212ac28504aa1a2c36342a58ac636f41b6872306ae209427c82a5121e1cbc3a688bb070e1a1c4af490f89f2158c3918dc08ee71acc37a42a5810e02143ea84f90ac606841b687230102020c48789231b861d4445d83870cea19f449e87910efe1dcc81382a51e9d370e04380850faa259414190f692470db439189231b8314bc6dfc38713f722ec3394923816e00a41348087010a1f541b6872301061d4445d83870cea19f449e87910c6e1dfc4fd877304b24092487c56309f20db43918923070e22ec3a8890e9247021c04287d50cfa248a6dec3831259138628984e09b773eb47d081a51e7136e604080851b6b1a5415c4db38a2e12f215bc081010a0c0415b4da98102020c6c9c57502620762384c08101061c22558c72f0d49279e3a184e293a7021c042867d0d0e26443ea898a92ef15c428288ea92cf3ea40d28f3492bf0e0c4af47738aaa0db439189650ee61cbc2b6856b13a6258e3448894920f1c8c98a49058bc217fa412c08700091dce4f389068e1315cc11181d68ccf12342564553895a12344ac453b8506199a013c087010615b401341bb843a075a013c49304c5007e00f88570376007c01380b502961c242a985150a751c263c6853a8aa7007c05a8027029606ec2a9465786ca1e9c36742b78d260ada32ac67d05060da4332846f1049154e558853b870625aa29cc365087617f20ddc539003e1dcc0dd89f106de15543be853b1b2625dc32a83830aa5195605a80270296021c04181851209154e3918087010a24b4487852f06ca0e3421d855306d20a0c6dc87d5050a17c44af89630496352229dc857003d14e60dd801f0a7236a442b4539810206ec3be8085056e007c3b989f106de155439180b9016e021c04187e304ae36cc6da89671b7236ec29c90290cae0e242a687850a7514e632a865f07120e342a6855306d21c243c285389b77020c6dd8fa702a240ca6ddc08301023d540d8902102ae40ca6dcc38312c936d604380b9016a009c0a58083093220ec11d8db5065a136c81d4db3816a009c0a5801f0ee606ec4f88087010606146d98d93120b259c6da89050932136c11d4db5810e20ec2b683831b6136ce0dd80b70efa021404082b701560c3a6d6c5e70cfa0a0c452c8a50cc936ae3f182569b531df4040808506020ada4ffc3650f4e1b4a4f3c18513cd25de1ab8976927f1c74193493d927e27fc341893c927f19dc33e893e9b271dec98341bb8ee6007c0dd89f1870623d20ddc01f0376054c0af8d9302b227c26c9c027016a052c4d78967003d06ee00f81bb016a009c0a589af12cf0e0c4ac4905810202141b38f6f03523f020ddc01f0376215e1c18da8837702d4013814b037623ac3b9801f120a1e4c11485d50af20e0c39188f512a60dbc2ae8185091a215c29c84fb0a9a253c1c4892f0d02259a482c0b5004e052c0dd88eb0ee6007c04080831b56055c48283831b62364a482c90511fe13e46d64dab816a009c0a581bb11d61dcc00f838311ea36c40c288578102020c42b8fa493e306144a5c0810106406c7a781b11f41215e80f81b11ea514be04380850cfa1a1c4f889648377215c0438005029a05443bf839f0cea04ac05a8027029626bc6d5814d02161c8c3b9801f070623d44a9894b06de15740c2848d071214bc2a681bb0a7208142bc85d512b936ae6d9895890af215c6d54db386fa26aa6d5c01f070625743c98da986f2252a42bc027016a042c0a589af0ee6007c095838311ea254c4ac8563030a123427c84ad10ae21a42be8538935f021c041849904c51dce00f8027016a052c04080830ee636ac6d48db5135e1dec6d94da7843a369a4f8c7d512bd274e4e984f913e126be4d78db7843a0e7a6dac08101061df46d9c1d7029a07624d7c087000a482c042808302460c8c3bf8daf0e3a15bc1428db506ee26bc4d58db3136d36d604380850106254c4ae895912ca13e46d9c42d21fa0d9c81c4db192a613e44ae49af934a13e44d74daf8102020c2b9821f03ad36b60428083205e0d9c87a4dab8102020c0ab815103a536a601380b50ee6052c00f8081010636a410e814d02ae07643bd8d9912d60ddc4dc4da98102020c6d3c12303a536563d484ac803f007c47b8123004e02d400f88f70ee6052c905897b0102020c0e98157043e261c040808303b21df43bd856f130636541914d998e7e1d826cac087010a1c4c38e8761050a265c4c884f9085a44fa3b9c0810106054c0ac81d2803f36646ca801f0ee605641cf497786260c8a3b9cd991b2a25dc00fc0b9016e02d4043808501061de43b9877b0f221e4c4c9801f0fc6261c13f82571306) (ReplayFast.packedGroup 6 0x3d72705c1b103463d42129c23104e60dec3d6838f04a538263d5926d026d36c631b87431b61381e394878682770ccc166813a9c0b131c2d04e038a8e167a700c025002a1a441ec4dff8aea4e4a6fec0bf004a37ba6fdc025002a0f5a6fcc56d0efd37de05f80bb00c21da42cf82029be737c474d8e85034a3a626f8cdf11d1206a47624df18362068c7434def8d160ba26f6cd5b0a1223ba167c2cf05823c2436f8ef09bd708040ba454d8d0e15326f4c301074527de05f80bb0b41277e4ef863d13ed379e34a877e9bcb122c2554de38e820d3c6de4865874e21926f0c9a705de277a6efc06500c23b8c6eed07104ee42c26edc06500c23b948398277216937666ec84eb09ee26f26ecc9c109da27626ebc27104e63be26eac0611e5e186c78c4dd380c60ccc8074961817e02ec03185a112c2167a6e8c0630922138a4e8c61b04e2247a4d8d18f1026448226bc35b09ae01844d88f0509ae26c403184e500ca45248a191392002431c1fc84cd137a274439e874113ef276c4aa8259123127468a4913900c6400426684e5017a1d843b182f10f1a277c4d3881312320bbc88349b1817e02ec03185a10b3e1cfc4b0c49909c521ee0308f008a3f02fc056847e89af149c28a84d70eb602fc05d80650b42431c26b851f017602fc2d0875b228606fc89c861b22a1147e26b875b017e02ec293851f0a2a168405f80ad004a00548a184850c7a190c4e289d113ee0f6c1e0912e89af0d6c28a851f0a4e13a46e78dd310f6135c4b0487b9ba602ec05f85150b42147c29384e9227237444d88dd50e720f9c43d4dd586fa266a4d8c37d1361374e05f80bd00ca1cf43af86310c661e244284dd180d21c4c3c6839f02ca484243dc0bb017e168403289d913b627242af85a910f6469c3c3861b21d1373e0328063067d37361388efa9b9715d41eb4dc980ca018479390e104e642826e3c06500c23b7c857827720dd371613a827320f9370e34a8dc197ca0c826dec06500c60c5c1a24db78d2a184226bc94d12b6255426b89509b6301946d3c5e90c61135e2af848b09ae16a4430887a837f02fc05681be9b3702fc012854105d9364e27a84f3122a11d448e4d89820e03f40ea4d45874e0fd41f44d3b816602c436449f1875e0bb24f1c2c5019e4a722a2c545243d274e90d82688df70edc39046f78dee1de437d49938a5606840c2924f1d911e660f380f303461e624c6c0d700e921be237886e9317018c030822902ed261e45d88870bf9260e248897f8e8e1c824a9c68512a525ee1e0896b8bc217f24b2c5730bad25661a6920c92a70efc2fe48e38cee15f447187050e06225e44b866291c715f433b88e312a520361ba895883af1df40eb880d03a925762f5828d058d2566344808b12af0d9421f8450823f0c6c08f832692a7155c2be8536929f1a642f3866292970f241e8803292631a1c1b8824b05ca0ab2496c519155d244e028809a91ef0e7447ac2e10da123a68998f0907ee44f2384cedf217a0fdc85f42a38d4e188212ac66b1155043e39e80698f1a1d7a014c3bb0981007e034810f132e007c1ab89450e5e1a9401487231262274c45d8387132624c405b80ab01020214489830b05ce3dcc15190ec805323d44c3870911ee15742b388e8803f0d5c034810f132e1c8c4a2893113a6095400f8987156223d445d83870102021487b82a31efd007e0348945016e00a413483571262007c040870911ee022c7a183331ecd23d62af855711d325ec013898285031c8c27e8563112909561ab80691262251400f80b7005209a4489825504b2263431b898b049634ec7f442559262020404281bda1563d9c150906e821f01a4498894506ae1e340de8d45021e1d7c12a898d050209544c68931017202dc0558087010a264c489830b11d20b9c12c90b30faa42a44c886c30cbe42ea474c98b132624c405b80ab12260c2c173824b04b241b2140c6431316244c125825920dd095649880b9016e02ac320863d0c72244c4c9830b090a262c173824b2101043e05c80b70e7e1cf4087825523c625fc4c6828113221b24353915084ab02e405b8087010a1c3c39e8254904b1e441ce45518c161c74190454d8496180a297c5111b3110a61ab878d1b6d0e3639e875e80d30e0c03442818b0216144f141bf8dba12120dec0b7005209a2087c0b9016a021c04187110b4208ea034c06906ae021c041896b125a0db4297810f12ba06f44ac802712a61c9c2af83890a96481c4ab81bf1a8e15e4085823b0e3e0c8a0dfc52f06da157c39383890a96020404184eb09160a0410084ad0216074c47a81a3129506f60408083037a23d46c981be8503358c2d541bf837a23d44ae8557125a14bc1b6878d0102020c4a987271b36255c0df81d902162e146a341bf92ba255c2bd852b017202d42cd8953091a1c9c055802b002e1df40df87610a4e253c23f83d7077a457a0dfc087010a1c3c14291b912c906f60c28d9b12ba155c295892d0a5e0db405c80b50106166c4ab93310af615346ea8388821f01a44b58357021e1c2447a818513e224b20ddc50d1b31043e3c68357017202d4043808312b215ac41d827f04c61c443b08d89073d01a61ab801f010e1c8c6de836d037620941c1852f11ea25746d389530ace01a44ac883b12ae01de39684ef112901a64a985670a5e23a41b687230102)))) (q (q (ReplayFast.packedGroup 6 0x204c8bf48ed9c1e44522e0c78f0f2602f41fc85c10b7a383c88f45c193624622296c78f07e602fc05680650a5a0fe447685c1090246222e0c0630b8216f4834900f06661ab2476d0e50b7a437a296c0650a5a43642de82528a5b0b0413a88ed01a614b2476c063201616f48044203939e002c0c180611c6e3c5c0308f2310f6018410183f300ca018c1fa8ee51d7a3c342668ed91c8e1e4c3c7878b0b82383c7688ef704e2249c06a80570e524c0c45c91a70f0e11741c888ed0275391e7158e4582c6176a71bc00b0306273c1018e45015a0fcc05f84811c8e38dc1f980ad017e120470091c69c8f391c725c0611c933c741fa8f129c8f16d471b87b89c8b02b41f980bf090238dc2da80610f723cb2721c0150ea63906349877e9c6f02fc05d80630e2e1c343b484e30b45080e1f980611e563c6c1fa8f11040638ae012801509760f5a101c0611e623c9410183f31b6302fc0568dd4939f002c0c180611b62273c2db816b1e09383e05e80ad061d37de05f8061004a387c11ac235035d273e6d880611c56060a4e1c9c3077e273a333c5590ccd36c600581831bee36c2706c0bf015a37ee37284809bef0fdc1dd8e370b6e37da6d8c00b03060fcc6d885b702d614646fd912a9bef05ac89c4db187e636c42e18519000602fc0568dfb22ce37563dc84809b6305ac8a144b7a25616dc897400b8306002c26b89f51c1a375427484b713da0f9c39589d90e9a22ec42c8db107ee13a428489cd0962159c09189029b6337540c1816b0016135c4fa84b713da3754274872b0e9a22e48d38e0d00ca018476f861b0f0d12de6ea8e0d0016060c1f980bf015a018401280151b62383c25b816b09720f6c31b84851e0112de00581831c1a37547078db11bee0fcc05f80ad00c2390477e8f01090a18dc4f583c1096e2732720c18302d63752707cdb100c205ac7834db189ae0fcc05f80ad004a0054707816b1c42451425c84850a5236c41ed4e0f87e602fc0568065004a0054707816b09720f6c31b8485123a430c139908a9c1f0fdc1f980bf015a383c2428e3782d6386a707c065123a05ac70d90bd0dde383a6eace411ba9353e3a68d4f1171375600584d713ea0fcc05f80ad00ca01844e684fb1c6e3b9c71e8f0f07823c8c79689eb1baa121271ec3f31bf537560df86371baa27b271bc00b09ae27d44e684fb1c1a0fcc012801507ae38da2ddc5bb213d38de1fb83f3017e02b4032916522ba433c24286ef1c7a2152714c3791309383600584d713ea060c1f98e41139a13ec714816b1c1938a605f80ad07e638dc24280611e3245f40328e291239390609581829c6f019403090d51e2e16ec84c425380ca43520c1c18304a63f626b3c8bb10b212c2129c06103063f6c0318d670016060c7ee80611d4a01947dd83f3017e02b424286ef1c7a3f1a0c1c18300160fcc129851f1c6d38f613a891c9c6f3ed40328fbd0b7709cc48e425387e6060c1fb83f900ca009400a8e3d1c6e3ef47e88fdf0b763ec4068851907b63ed42fd82529c7b3f847ea8e3b804a005471cc51907ad38de03080631acf16dc2df817683070184756800b00c23aac0c18d671d420fcc71b8ea69acf018c0308d670a1e05da71bc4c700c2019474e8063037e001c7578e9b0c3605c44f687430c6a1c6c2714dd1804a00544bb83d69acf16fc753418380c23aac0318e971d42002c0c18e9b02e23aa42668ea70b7e27620c1c0611d56018c1008177030616dc753418380c227dc755400b87e602fc05680610b4a060c6e8847f1d4d001e03180611d2e078405f80ad090a019474e8ea500ae1bbc0df8e9f1d5e359c06a845d0c36001c1f8800b001e356a003c841253647a494e8007027137462d28dd09c6b17a43054e338e361c3c2714dcd9b9a3ba225bc4b70f7137460c18e1109ae019403180611dca3af47198f2309fa13dc27889d513c237443a3833312d138ce0308e2b82d63c02712c6510c9e17a43074e17817a02b437386510d2a0c2a0c1ce171c4a05ac0c14e27817e02b4319c7b90909060e31983f31c4e0fe471586731186153c2d785a90aaa158c6fb8065030638a43dc8e2c9c5f177c2fe4e2d81a20194031900f21be07841669248830702fc05e80ad00ca018c242900f21be427c0f0803904e6060c1c58e2d061e447a716c06521be018c8078dd30d5938ae71383f907e6135c05f80ad00ca38ac24290df213e09cc4934e2b9c4e0fe431984d700ca249c714ce2904e609dc86f86ef216d38a683a909f04ea1bbc8414e279c4a135c71384fd09ee04ac4ea4e278c660fcc6fb84d7017e02b4032917321ae1214377911704ea249c71391728c6718cc1f980bf015a11fc8bb463387f20fcc70b8e2502d602fc056847f231518be319870f0c5d38961f980bf015a389423f8fd89c4f19cc461854f0b5215543dc4e2587e60fe428f80651f7a135c7da82731c47249c339856123f1385e1f980bf015a385c23f8fca9c2f385c0b283f3017e02b4711847f2281388e1f980bf015a0fe423f91349c3b452c1fc913a9c2f018c030817d1c2e0fcc26b852909723872710d13107ee44ea70ec3f30a3e386e89a8e1987ee44aa70bc3f300ca009400a85091c1a0fdc70890c320aa44ac06883db0bf6422c129c03904a538461f9851e9c1f09d487f4dc79b8a371a706c51f2269382e705901d0352) (q (ReplayFast.packedGroup 6 0x392e00585790402060c0008e4f1c960fcc0308de11c563ab24e1c3f3017e02b424086911385393e2e1870c9c9b018c0308ebc93870fcc4e14e4b8002060c00586a90efe1724386c16b1c891aa62bc80bf0176018c030802500421c5c38687690336387c91084e709a61aa44eb4e2b8ef21df470685d69c4f05ac7564e218dba1b1a2e0c3f300c601840cd8ebd1d86170c2e485c0833f00040c183f300ca01847728ee90b8617240308065033e1706706877e8003060c71080011c4e17242e185c09c4f02fc00080ad07e611fa000c001030644d40b58fd88f8f1f1c0354e2180020fcc7108de11fb238347ee4e218ba60fcc05f80ad1c3637ec71049cb8b96147a000c3f30016060c2e983f7139600040b58e268003018c7cc84d30001389e71389cb07ee174c00583f3017e02b403280631c363fec85e84811b061bbc87f4e2793960fdc2e9818300160fcc05f80ad098e00040b5850f08fe386a000c45b000602fc056806500c6015c7e88f991f72147c24086eb03de170c3778e431f8a3cec03c80009c1f170c3dc49cb87ee174c0c18e2102d63f5a2e9c18307e6009400a83d70972272c00580bf015a018428c850908fe3a9c03280631f363ef47da84d30ba5380670b8deb9052203c7074dd582e2076a4e5cdd51fb2272c6f0c16b03053766031871b0e1e139a6eac18307e638442e18061034e37524e5c3f3004a00544e583d69bab394441c49cb939601841f98183001602fc056806500c612e47508fc91f2e3edc7e78dd51f5a172c24286ef0a12360c7e14dd580c601846f549cb830638f425c8fca90bf009400a8203896a0f5a0c6c71f0e26139a0c1c3f3017e02b4012801503060634101885f13960f5c2b8847e93970184477c8ef1dfe0fec89448ef87f20fd477e485f8406060c1f980611f9a3c0c89b8e2b07ee44b2101c1830aaa002c2bc8d71040615ac2b8885f06b60d344778dd50b0a272a6eac00b0af235c40c18555040615ac2b883f3004a00541eb885f06b60d34477806500c2122c256854b118626c449383bd1e1e433c139909493631cb43a648ef9392275c4f08955091a1d441de87a90955217e1ad89b1139213ec4f042039c2206360c1800b0af235c41cb8e4b031a058c42f820322e60fcc0318dd907f6455480484bb0996272242fc579031a35c41f9806110be37641fc84c907ea272425d8f0c90bf15e46b8806500c623bc86f900f09a6427c2e9c273123106360b185d88307002c0308183031a0e5c725885f1e46276c2bc8d7100c213242e989d902c638024edc0611e2d217e2bc8d7100c6217c12991732012445426589da8ba7058c2e9485f8af235c4032806307f2437c8078d83223d06361f980bf015a018c0c6800310be0fe46f08dd5202537861f9800b03060634001885f07f237842bc8d711c4e360c8914e279c9a06326f0c0bf015a01946ea90e690bf063400183f3017e02b4032885f1baa436a42fc18d00060fcc05f80ad00c6217c6ea900c90bf060c0c6800307e602fc0568de110be39443bf911b0dd612026f0c2c1031a09d4069800b03de4922000c0d304ea0b0430c8d5b0f5600040354d8389a6276e13a89188c67132c48c418d87e6018c030818d013a3bfc78183f51e0e3bf47288d8307e6389a0c6ce11001606342bc8e370f1e058c2ea418d8306002c2bc8d7107e6018c030818d1d3e3a9474b8ea909a60fd47568ea31ca218cc4ed8de11231276e03080651d3a3a9401280150dba0f64757863713b522261f980bf015a12144ec86cb09fa27841aa89de8c6702fc05688890c65060e1f980bf017a02b40308df70306392c7278ea51d520fd47568ea30dde204c72888890909393e0c18e4b1bee0fcc05e8e4f07ee0fe47f18fd30a3e204c72888889c9f392c05e806300c23f247ee8177072a204a725ce451fb20fe47ef4e4580c23a9a700c5a71da1276e30d89da830737dc1f980bf015a018c0308183072e391477f8f0307ea1ba477e8e01090939161cb8df707e602fc056806300c2387437784851c8a44dc1fd8e01225139161cb83f300c601841fb83f9225a38067288d83a39205f21cbc87b226a0fe48a041838016060c1cb8d831c1e1bb48bb85bd80c216f47934d838016060c1cb8df7017a02b4374830e939f45641fd917c8a5b0fdc1fc9164830737dc2bc83f30efe058c2ea851f0306383c70086e722ee14b42dec3f9231514b672588ee83070fcc28f80610a5a16f4477835d1c2e060a477c0611e4516f622d85791ae20194031805707f241a486f900f01a2134c477813a8a5b0fcc28f917706ba385a101c5791ae2018c0308ecf1e32360c75c84cb13b1060e1fc8f2680170fcc0c1800b139e080c2de83f707f239142964e47817e02b43fe91649c8b38ac8b185b522b914b610185bd0306002c4e7852d1c8a0fe41fb800307e602fc056877f1ca237548b24e4587f239148a045bd8306002c4e782030a5a0fcc2de917307f6455472391348b7b273c2de8e4f22f916f610183fb0016060c4e785bd0b6a14b400183f31c9e4564729c77f1ca302fc0568e010901393e101800b0306273c2de85b51c9b38dc00187b89c6f0fcc05f80ad090126c627a84ed13a923b617082751bbd1706001877e8b7b000c1f980bf015a45ec1fd915722fe45d47158dd48a5b02f43c9878f0a5a170447685bd2232) (ReplayFast.packedGroup 6 0x38e423f404387e602fc05680431c3a45146c88e2680871eb402181a70002018c7fe80ef07e6490401b80bb004a008400a83d70fea12947bd81131bc206840cb902c834f389c1f980bf015a364403080010216067e031817a830717242e1877e826b07bc269813880871eac936800b07ee0fe40008063225a44ac7fd80ef0086172c25b905109a61aba021c00b07ee019485e912b0f66207c3d5861724be0fcc05f80bd015a01840118485037e1b2c37788e921fe117430d82c504ea0bcc95486b1053635f4879400b80860fcc0058135139644d209ac00100c6010c030810b02f5010e00580430002042c1f980bf015a018c0128015030604d43fb819f222e3fd488a847f07ae16fc4bb911911da18ca0cfc7f707e604d40058001008600dc03081a7105e03bc472819f0f7e094c07a88e78f5a49043fac0ad004a005404a83d70342393a0cfc061034e0fcc05f80ad22ee067c3fa48e5905e034c08583f3017e02b4032805711ce45dc49090db22de0b0407a87ab1ac223948bf4921804a005448dc59d155e0f5a473c183006e0fcc473825304ea03d43d6838f21323e1c1188025002a0a9c12885fb07b1239e08580bf015a009400a8e5108fe12041eb83d912ee1b743218aaf0c0a1674476823d1232249c48d89211b2610b48b548e583de3612417c0d3006e01840d383f300ca018c7f88275201201ac80687b3103e1efc7a2806300ca3fc416080bf015a120436582f3054e3faa3dfc0bf015a005441787be8fef05c400542b1854e023209ac00b008604d40b889ce826b002c02182b102e204d23e5c2eb06e20e4a158c3f3017e02b46fd83f3017e02b423f8061034e47220c1c18307e602f46d8819f139645da0cfc3f322ee39444e7418380c2069c08583f3017e060c3fb917683070e5405e9355102605c41f980bf004a0054129813507ae0f64557860505da426411e82731242246c2169168826b45cc1fd91548017010c000800b20a604d48268183033e0ac43e590648fd71fac23f47cb815a005404a8061034e0fcc05f8deb0ae611fc830419f815a005404b4183806e3d740658183033e1eec046829b017a02b4722419f80c63f9407780650f9641120c1c0bb004206840cf41358002002c02180bb004204d40d08183033f065c70541838002010c0058183026b018c7f280ef00ca04d4822400b833e38ac47281e300860004068803707e6019403190d52012445407780f504ea0b043d587c724da1694357800b22e6239c7214e4f894a044a472c8e51c56067c021800100ca018c89a90d5201203bc727838b06664c9a727ce4f206e02f40568307061e1a4c8bb8061034e02ec0108deb1cab15bc90f4e4f80c6042c1f9806100f6393a472ce2b033e010c000810b07e6018c03088e51c9f05dc031900900ca435472782cd1c85393e03290d501a20dec84c4e4b8eb63802722c357060d390e0f080ef01a200dc02b87ab0f5a1ec4936861924820fbc35781130412131c25285a50afe135c2944e2b833e000405d80210342068c0cb90369c4f00040858ddf80c601840ba419f87e602fc056819f08fd23b64768ddf1c4309cc83f419f8002067c03081a702160fcc03181770fd7170c721419f8002042c031806110ce067c0bb84e90a32143c29288fd12022424396874d118210f41de83fc833f02ec0d080210002010c0c18e0b033215ac0d8810b07e6067c7288f8107f63e247c585b71c55067e0318061034e1dfc2e481768307068405687ea808701840d3800107e6018c77f8eb901de067c0218f191c423b3c0f0813924f61fc40c18f170b8639140668e269c8b170c2d2806100c63ae40f081a7041206c4713ce431d193886030804302e23c623d1c7470691010e03083f3004a005402184a509520f5c785404380c2018c274810b0176008470787a31d1a010c7638199038605da021c0610216383c3d18e8d015a005404a806100c63ae407781e702721f5c92081a10226010c76b47a380c2018c75c80ef1c423b1c0f387a31bc1388605d8021243d383e2748063155e272427285790b16135c4e684fd13a9067e030819f1e2d378601e81a90225276e01280150ae20f5a3e5d27b026d067e0cf80611e39067e71b800100c2060c0d3810b1c1e067c2e9c06100c605da0cfc06100c63ae42df85cb1e36132c78c418387e602fc056847f13b5002e265800789e213d426b89f48003018400581830002067c6f085d3000e05ac752400787e6001c0308e26800f018c030817102d63a5c74d84d3000d174e05f819f015a0fcc6f084850002174c005806500c6018402b8015013a3a8477f8edf1d6a3bf422d8f0703de134c1d381bf0dde23a4778861b07e221143e58e8b0f5e1ee26f0c00100c23c040008de11c891c3636d877e8d53018476842cf80c23c9a0cfc0010306002c030819f059e1aa40b88ece8d53018438685cb1da617243548e4f07e61dfc2bc8e2a9b631b9c8e647cb80f20b0406787ca859f067c000818300c23b342e58f00833f067c00085d30306002c1f9806103ca36c404e8eff1dfa116c78383a71e02170c71082cf1c863a2a167c0bf015a018402b8079019a1f2c16784809c43018477f80631d6a134c22d80bf017a21141f886130c3638847844db18002060c1f980611c9e392c78e8061034e36c44ed4e438b9202fc0568e430901))) (q (ReplayFast.packedGroup 6 0x2a4021817107e6019400180f52085000e004805d00160fdc00180a9008605c41f980bf017a02b4052813b20ba1d6c37788131c2e12142e18828814b017405480a502770fcc07ac0bf015a009400a81be814b002400583f7000202a4021817101de412c70480f48127170c23f400980ba002c1fb800101520fcc02b80930012384406880ef017a009400a85a50a3202941eb81e101de04dc93d87f1041208340d8838b1f0a204c7ba40a58b4a078406880ad002a029409b409383c2034402e800b07ee000400180a901de0fcc032851f0b6e1464049813b026a063c868413b8b4a03440568015014b49ec3f8870b0411024e05485b70b4a078400080ef0016019471e8f6921a206c4404813480bb002c0008037000602a4021817107e60194049813b034e034402e80a521c21d6c101825b00d5080e1fb806504064332052c0d107e60fdc0018057001202943ad825304063804887425380060dec129420387e600dc07788e6814b0fdc01b80ef07e645846e480a5214100260f080d101de03d413a82c10f564b1c936925f0d5e0f9c1f2800880bb034401b80ef00ca015c12f820321c20174850425f81a202fc05d80651ed63d8c1bd87ab24da04d43578e051f1d080e3ad80d107e600dc00180ef0362080c12d806b0f561eb493692410d5e044c26384a50a51096e7008dda84071d6c06883f3006e000c077805700ba080c07a82539c024202101c1b1006e03bc9a3405d80f201720d3c3f307ee00dc077806500ae416c82381a71ebe01e4065903f00bb08c402e837b07c235720d3d03f00ca411c01b8273014b08c4129405d846209cc03c80cb06f61eac936925f00ba04e41f180a504bd04ee000800b008602a404983f702e20fcc01280150276080c82d413b81520fcc42f80a90086002c1fb91610eb6019486681e101a21554000803701de0fcc05f8057004a04ec2b7857505da14a48ad84c700fe11541d586af1ab61f5c3ef832f108a096c1f8413b8152010c00583f722c21d6c03290cd01a213a400080ad00ae005404a8f8300f206c448189090ce6230c2a785a908b6134c09d409387ee05c41f980bf0176009401080930ad6276c2b985b303320bb482d915f206a456c26985330f31024e29285190b4a0fcc1fb800302e2069c0498e3d22c20fcc7004093806e02b40328025002a413c88790b501a207841ed85fb210209cc1bd82310f8e1eb40d081b1071e3ddc0498250834f069c17082751bb5069e28c817101a600dc03587ab24be49b407780651c7a0fdc866905b21260b04357823107ce097a07bc4a30e4102a600080430016042c1f9806500c6018405483f907ee03dc0d385bd21be45744ed8177072e447c06982750582427c6e9881c872f000c05e8396834f0004085806300c2069c0bb44278362068c7a941a7834e03dc2df8d710152002c1fb83f907e6019486791631c8e360c42a41a781ee171c2e783f30152000c72940f78016010c0d380f70af2134c6b8842a81ef002c0d383f301520fe41fb8001006e000c0778043021602ec056806500c6018426b81771c2216f486f915d0b5e08b421381a11c0203dc88f45af80ca437c1ca911f04ea249a213c0bb015a009400a8dcb0459069e1f980bf015a11fc0d3437f9ae227620d3c0a900160fe403181a709ca15e421386731186153c1bf44d580c6139405f80bb0ba5109e03285bb21bd069e00580a907f2019486f81a709a613543a688c30a9e427c139891d06ff019486f909f04e638b42d741a7800202a4005803707f203bc085806300c227643398177118608042a785af0b6204d42af85630fa21f5a054c00b0002042c03081a707ea13342138f0d0152185c4ec84fd06fd185e1f980bf0176018c012801509ca0f5c2e9caaf0b3d0dfe21580428153002c0d383f500c2109c78680651dca16f400084cd0086042c1f980bd13b602a41bf878b0bb6174c4c58355134e277c48c86cb05de473477b45d380ca018477280bf017a009400a897707b63b643218639239a1b1c77b89d11e510dfe0858dd113c102a600581a700c2109c0328ee50002133408580bb00c6008427d8e0f0ba625dc0bb898b043e3b649818201134223f40cc823106fe23141b98ec90152161c13883928ba7042c05d80ad00c60184010801513ae05dc10f89010332264c7648d59012a3a42213c001034e002c26680430216019403184271c22171c2df898b1ae2269c1ad89e109f6272425f87110e3e0d241be8954896f22f4981442b86b62782213c10b0ba5069e000810b00c601840bb8061034e3c8a1cbcdb11bd5069e1f980bf015a0004005847f01de02ec0568061004200542d285bf1ae23cac0f7845b09a604d43ef821f085624042c4852b03323b2c0d480951d25010e0308043034e3c020c7ce51017e02b423f84810f1e276c3bf404387e602fc056804301a2063c70e91451b22415a0c7c04301a2034c0658061013a0fcc0c791031ee61efc824418f87e602fc05687fd00c202741f983971c36217c0c786e7101d063e02180cb1ef603440c7905484a702b4012801507b2025c3fa85fb05361f4c2138250831f02f40568015031e0c3a021c0650086094c861837b2115094e021800b07ee019412990bd06f6421a129c001006e010c03583f304a6371c05f80ad0ff9094e1f980bf015a009400a8e1d037f) (q (ReplayFast.packedGroup 6 0x276e20b804d083d27462778a82939f00044e045ffa3ca17fa4e5c7430c692726043919f097a12fc1d7811d0065222e44585aa938f00044e349c38002266a413c82706d11fae39687ea93770b4c14c49a790d6232a4d0c0e300e9264e33f8dbe931b1d0c26e498b8bce1cac4598962930f152c446497b848e182a4b2c909096f12dc46f495d8e361c3c26e494f83f204040cc48d78e52235c44c4921970a12ba484c7310d421e1a481cd770da209c431049018e7e144426e48fd99421a8464e48fb8a4e105a478c57d0b023322476c4f309fa329a24ec49d0e4123a62c28cf491cf19e464645d78f1e175a472c8bf0961238e27c84b087c30f840be4023804602f414c48d386f2311244ac6410c59222627b84eb197121d60f980c690ab0c040df484b870e2ab241cc20501e920be1a8833e905713dc27c8a7090531ca4483481d89ee13e4663480d800223ea404c001137520162788cce8fff13dc27c84eb19751ff60f9822c8fef1a9c61c47f59a6619fc69547eb89e622523ecc56910191f4e066884a826f035409b47d180f2278a32ac36d0ca91f1e0688208872b03941ca42cf8e5a0b3a296c52d139d1efe34d88e28f5f19e44bd4799807a21d23c1c78f0f051c2e2b88db2833707ec0cd46c183f6004a26ac97709a91afe3c88de88d631a3c4ae46af8cee253a354c55f1a8d18ce3488be68c4b037441546178f16474a2fac68d11a504260fd81088087189402141bb8f1606ea2e9c12312b1173e024898c8b93013c3d742a985b20aa22e3c0b101660a4c01882e88b8311ac16d80c68b7b088c4b245bb8a0e12f22d7c51309c9151612586871a91147e16a826e872b0e5411644d98cfe17f225ac5eb08571a3430544278dae35b433943e58e3e0d121f1c3a707d90f863ed817e87b7037404c43979a9a0dac1b78a56871f0dac1b78a5886f71a0433d86851a510b3e277848b09b10ac62138d97203d09e62b884be835f00d40d741098212151212fc0490826263212dc0d70ffd094e249828884a307ec69a42318bea00ca101c7291a9d06fe3c886f8835f032c6b2806a834f377413a8e208337119c701418f8f12061e1ad875e822b15cc076c78f1c8102a635f80c50d81010e38787150e36486c16a826a80171a142fe40078e56177c4c386a48007000c4e684f31391000e27c84ef13b1000605f80ad00c60fcc000800b0086000c054800707f2403c23f80a90006002c000804300c60184085817707e6001c1fc8063201e0fdc8028e5100c2066c8e4400780c601840cd810b07e6019475f8eb307ea3af475b8ec31242394475d800713b603b46b88ec10992045458f89e0822b018c0308ebf0176008427d8e0f13ae05dc299821f03323ac2076c06300c2066c8e340078c2e222426480068153000c02181150152018c1f980bf015a11fc0b88fe6815304540018043001600040c383f301a200dc0318061033602fc0568065004a005423f80a91fe640441eb83d90eb612d42fd8e011fda3fdc139823106f61eb4957838f026e09440768f46830f01840018063022a384475e413783620ac208ac00300160fcc08a813707ee170c2e4806300c2066c05f80ad0efe39446fd9006826f000c2e0411587e6002c0018e3b0153018c72683f7200502960e18094812704e43eb9241022900262ac848d0955000e000800b008602a400180090126029207acd630b6102961f980f5000a0fcc0b880611da2217c0528ef71c963c9a052c3f300c23c8422a807f00ca3b9407782c1026e131c2698f251c7627da049c009000602a40218171000203bc005810b07e602fc056806500c2009400a80f507ae0bb425284b51dca3b440f080a51dee024c16080d51d2202540ea85471e4a116c2698dec814b00541f98009004a0f6405f82e901520f5c2f5868d096a387c0218deb0c15024e01e852b01de3b440f081b102261f349368011026a062c79285471d91004e2a381988013000c05480430002002c1f980bf015a002400980a5012611fa09dc4e70a51024e0b880930276009405f8e1f01de16dc28c81871386060a0c3c1e100ca01847708ef31e220b0406a84d308b6356a09dc3f300c23b4c7068025017e387c056818308fd04de0f080d51ab50296054800300260fcc05f80ad08fe00142e185c90a321dfc1f980bf015a018424089c30f723c4a049c0bf00c2009403f80931c3e06ba049c09307e602fc05687ea812701ec03f807907e602fc0568061030e3a1c7478d9b1d2a1ee47068839090901763c883a08027000c03080091dee02a40218001002601740b886a901aa078407780bb00c2008409b927b0fe2081c0d081a3032e3b22009c0610006002477b80a9008605c41c886a88013000c054804307e60024167875b1c2e004c7124057819a1f62009c061000602a40048f0d001601840018001008602a400482cf0dbe3ca422e805d0c361d6c6fb82e101de0fcc1d38e01012618dc02b801309a604d48f583f08027000c05484e900c23c942d980131c46247202bc061002a01f403c8eed1afe3a42009c0010016000c02b8013077e27e2049c00b0006000402180a900120174167875b00c20b8402b861b11e2247c4fe8f0d002703bc1d380452606230440282790462004c8f4813680bb01940308ee480130fcc05f80ad012638dc6fb86e88007002402e800b07ee) (ReplayFast.packedGroup 6 0x1d2439045cd8c9e47cc3138575092e04743bf8721097e1e542e68d889ad3014c6b483d69dff039408d831f064d3bb63478767081210340bd8177239a087c15d8795039e1dfa072c12301c939d61be8379170d39565c580ff87062fca072ce07010a0a34147868f0bd6183c3058f090d76039407f87670c4e024431d8975006635a618b874e8e67308461a8c3f1cea304a1b4cc8b0afa3252109ce4b0e65039614680850d1e1d9c15d830f015a02bc07282131caa074a07fc68f0bd6182c7038085051a0a3c3078f090c761aec334827b0d2e1d9c04780910b9e0eec193871f062603fc3ca877f0aaa15bc2ba81c9039e0f5c01280c706d215e439984b716f30df4467cbd317762eac73a8bdc8e6712dc71f8c9486d307fc0a1836906fa0de45ba8b7916ee233c5be43698ffe1ccc1018eed1c560e0c5c840ff890215cc10f877f03aa060407f85b903f605dc03180c681ff087c77985d909d2146428780ff06d23ab4411c67306fa22ec1bc885916ee00245bd436986fa0de45bc8d6916f503fe39986731176208c07f876f06d212dc5fb858517e903fe77f838301fd1cce3998ca492eb00044e1837912e93c26363864f017e252a07fcb8d1ad22e3a07ec0fd01fe1c82759c7291d65084e3bf81db04261e5277fcbf71ad22fd26eac5751baa12fa77ec1f70b413bee0fb81d49df3487c0e94ef38ade0982776ce2b17f1381e2f5868f0c161a3c15a86df1c0d38fe6458c711cea3182453ce3f18651cce63f8733114d3ba625082889dc31a0461948a79916161434088a69c0f0ae415a808f05ae0c3a2a9c72309de154a25bc4b71c0d201e40387ec9da70054012806107ba1062768cbbb06fa31c2765c2d30615333e66784fb09de32e2667ccaf09ea333a764cc5309ea318a762cd5302ed3b0e2f089529273000449c41af854e06ba760c42d230d33c6246848b19e13afe246848b18e53af634d8d6f0ce53aee291892e9d6f44947ca82a721493ad609187769d671ccc39a8bc69d631cf43c58521243135a63998585091e35a43c34eaf8166168a756c55b0aca335a755c3bf0a993aa6246848f19a53a9e2ba84be90df21bc8d547eb8e461faa2f9c08903b508c62f98230920b19e44824ea39b2a19ca434c869110924163a691ad12093a8642c8e8509591dc63b888849d3f1344212858885e3149c178435d8c920d726b2c7890e820d3c6b24e9d8a221d8a715c57d1c553a6e2f387390d32188612c86209d3305440ab81d49d2f04c40ed459b88ce166a110c2211d2b21bc3314e938062128a748c42d0895353e33d8d4e9d1f2ccc1258ace9bbb0f0c6ee4e8d85ba274a745c0b30b413a2609183269d0f030c23f442785de109a742c10b064d27fe175837113fd3a0e17582e7159d3a0617386d09cff0eec7124e7d89361c8273dc2e7084d39e6920883c90d321a47274e77825a0c9a467c4f7119e47d273ac3bd09ee483c004435d8a4e0d748ed4aa385de2a8a739c77700a20762738c94b0c1139be1aa87629cdb0f4430648a182e22282735c2eb05ce2b42734c3872755399e23382e89ccb0ef48fa4e639182110431049df8bd2277a4eec69113b939864ef8e5f85ba09a272ec5e90c19396e3488be69cb31a443084e4b8aca392a21fc48d085a13dc1de84ab089610fc42e4e578d1219ec5884e53877a0022728c6890cf62d323bbc1d50eee07623d1c1450f45393e24691aa9c9b006c01883d698af0ef462b4e4b8ac2156c66a4e478af23722716c67b1c592d7633d868916b9224644886a499f71cbc3958bb499832f7427b8baa996b053426f4cab98ce13f462948ed976213ec5d147ff99561ffc4768e4691c7157c4714cab995632d46604cab9996338427a8caa996b13bc27d8cb4998333042768cfa9c8f334c2788cb29c8b119c71d4e438bce1a643324831810620c210dc21b03b6035c0bb4e418e5e1cb45c64e3d818a02cc185429385a60a4a089c1132486082271dc3af05d11efe21687be934f15ec4d3919896db19ec5b64e398cf61a245b74b138cfa19dc5894e378aea049428e84c49c5b1a245aa4e2b8b0231ca713c779073d388e6b793029c43156c5e448338a4e47621c9c83307252db6340868916d9387e1d782de9c3b457c8ba83f71e49386e5e9837d1915385e2c2857d19f52a5e70b8d0d0aba2a5a70bc5570ac62a32708c5610ab63202707ca5b0aae2972706d1ad0e99235e46b8d5c9c131a442f486370c1136c633c8db09c0715a42b08a969c03147425f4dfb8ac215a452e4ded913219b43104d618d22358242ac69310a937ae8fc86729ae719e46b9896a9bc31a1c1c34ddd911a25aa487c3c10f5e2236487888c9bb712346e9c48b19e5374613486349a9b353495c4dc98d4e1cc43c34dc7878628e26d9c24b235d36c633e8b369b4311d442647658c92149c3b24d9b860e1bda6cbd3490df9364e9ad86fc9b23153c6be4d8389f229b26bec5810b5135de3938da09acb18f43af4d638e561a9237dc3b50df535863c486430de5353606280b31a9935762f386a70cc5356623a86f29a9f1a143448b629a9b0c1c4fc4d498a6a113a6a3c60f0c1619141eb4d298aca15a42b08a7699eb15a45404cc98ad2295a65dc2e10569329e06e809493f728e44fd4be78bd22ab631b860a93f3118423486f893ef118417449e38d0a001a4efc7430c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf45ee857d119d374e1de84509b973c0c8828275218937160578eae8d5b41ac796912320261ab48734dad89d213943ff4d9b862e25fa29dc8230af23bcc2118dcb260622ec91e853b162e2ff45ff85e70cfa198a29dd303117648f41c18e57172e14ec58348d786fa0de472b8b8311ae2e02399ce4b06f21cca64acb8f0afa2e42638cef7221e0fdc88a40e581ca300e38e8e88973715bc5cd40e58d2203943074ba3827e05da5cdc4a1032a2e6c7338262973715bc779828905d206548f34b799d52374c66b419383260a225b0c77b0ade266e4fc92b88eab2e745d184f917550c4637e87550de903963488be701c909163a2831d0e41064673a819081cb039414d808100a22284122831092eb0de45ba48f187062fb2188c6910c162c742f580ad017a02fc3648d9a848b039414d80510622039414d88a10d2225d460782450ae61e3c47886f8848b039414d824512eb0144040899a848b039460782450faa25d45b08c9518e2300c64f8ca30e4e157c1b686a71b592d863ed8b6092eb09144ba85d31ce925d660787d516c213a43ff81230ba60c9c4ba871f0e2615e426e4b61981e1f541dd81230ba60c9c411871f06c715e4779811c848b303c1224235846a0d8a411c9751d310476411811c8207040c76a8dc520dd09963ed837904ca381c61f493989fa3012132cc7106f23082072c05101ca0c44132449d8e8e1272132c2650d220394028808112722c725a3c2850d6e0a4258ec60b0e3a17b42f78327137f046c019426581ca01440408265181e266e57180ad1e1d203e460843d06f22c645928b2123222c72132c26501ca0144040869112723c3c407498b86320c6c019480f9142014457180af016634ec37c877b0f1e203c1eb91f307623bcc90f8eb4901f15e42d0920b0ba6262c3ed8975101d262e4c58e75167d262e7848e988d631c8c6df431d863a1ac2478c6db000a1dfa450c0510ea5203e5a38b6109ee2d3a14bc1fd02f9091613280e5052e091474447578e46262a386c4991de5099630280e50d221d9c2fa82850db61adc148803100a20992081c70d02051d56232847e8d630c7c019446d88c611fa11ac37d07062af2109c0011229083e16e826a81cb0144040821301ca303c1d78e3b017e3c2a0ffc80f0c1507262b085b08323300c1c18b9a82831604679410591e20412072c21300a2039404780810d221ac415a82fb028215d41e58125241600143bf86e90dda182c38d85ef097e23540e4857908da3bcc0c88001137e15f44e741918066031c107819103a9072627481c90002271c784899a839300cc0e48599032a098a0e4c46d229e031c0c888a082831a4435882b505f6084c02880e50b9e0f5c2f6860b0dde1bb411a88d50efe07240e781d10ade155402883d7004a023c1dd85cf01022de42bc846d018e07fc0bb814302821ffc3ab87551c563c423abc7ff0ead2de62e98b790fb63a641b44b7992ea2de2788cc910d4e323a358c21300a2020401186b1018a0a640188f0b07ad1ac6109802300a202043588f0f87963c2e0928cd49e134c0c10188c306f2153c3fb8efb8ac216a266ac11f064e0c6401946b19b1e0abc109805101ca023c1dd869107ae47cc01883b10532030400288d508fe1be43bd86b11de615e466a87db0ba63a646518b9b15ae327c353825921c53a661018dcb9d320e0c6e54e99972e1a9c5ca4dcb97fe1a9c5fe4cd58ba639d44bad30311720de41be91a7170637245c047f78fee30ea358d21f0b3e048c19485d311423a6427287ff23121e1466a443f8cf610fa109c05101ca1a442f585f5058e1ac460783af051e084c08f91e68e1b09dc1388ede8427303c0478051010227c44ba82128dc304c41944213892615d406389c9032612e477d828881cb1a440728213056a1b7c370860b0e2a17b4132cdcb0efd084e34882db04ca0a64234803112f600141eb86db04b9039634887670bd60394305856f0e19039634780e50bd6084c77fc6450c153bb6783910904ea4322109c0e50c66084a3c3c85f0f0d084e3b3868f01ca17ac10985750efe1b6c30542138d1e17ac109860a91ab15cc46a4e0789ee304a1b4ce4b06d232526b4c1db03b2083c90f421381ca1ad4703828d0bd61a3c3b386db0dbe1dfc1098d69057538fe2bc84b69ad315cc0428697011e02442e781d1039e183c6a383bb004a031c193831702ee050c3ff8cd484271a3c07286df04260aea42fc37d06f22df42be8b7a84271d9c34780e50db61dfc2b984e90d6a381c14680850d2e17ac04781cf0392183c1dd885f018e07fc2bc82130ba61d5a0ffc529028607fa66ac7570ea9332e091832899830de49474cab99822eea3edc7db18c231c427b8c948fb732ac27d84f918b11d6610f85d88eaf208c73a436986d238fa3aac21306d2047672a867311762164004928081cb381c147828d0bd61a3c3b3860f0c16039431c86470d8e02cc235830f057602443aa91f30aea125c08e877f0eae12fa3aac6470b9e030c8f383b1079617340e881cb0efe1d643aa875709ba35a43ed817c8b9b0d6c19441059996161466a4103a15e371477840e59dfe1a3c703828d0bd6182c307876701ca173431d84090d8e11ac08180f901fa13943a441039c0e0a3434785eb0c161d9c30780e50b9a3bfc34785eb0c1618ec30787671dda04fc08181051b13) (q (ReplayFast.packedGroup 6 0x1b1a46ec5df0cfe237446f88e1110e19b43d38902861f0c3c0328063130a0e0c417895a8eb70b9c3418e228dab256c20cc38313090c3e4f989ad05de0c3c032862f0002270431d89eb0cfe19044fa8e230d3627bc77c85f112b61d1431a437f8002270405f80ad00c601842748e3313b21cb42418d7307761062187c9f3135a0bbc05680bd061e27b41bf89f50e561a9446087a70d421b521bfc2ef1e12018c26b85790d4244748858ff909a61d6c1bf4f0980ca449c88d861b21713be61be89ac9dd319fc33982ef1add3b56263800313aa13ac4fa4ec99b1a0a6209bc03d026d143639f850c906f15e441b48d78d16235a2dec7930b7925ae33c896a8f3303343cc47fb8ade1fea75bc6951c2d34562b68d1499f31d0467c47a180b61e82378c0dd0de13abe0f08e2a9bc31c946f04ea98a26107a73ec725070d2ade2ad835e8a1b14343ae4427884e2ada732c5651cc9395e02983d69b5b052c18d83229b27146413c4cab9b261bca4d7c67b0d0234ca17cc2bb05720be414c497b8182030c36242a9858e0aa431a48238a5a3cb23fbc1490689127618e849c81af035c04b47558ab6159463247338c22182c2f683d68c0b1d1c27143698e3a1c3c1a142fba4ba1eb20e6c56f135d050624684ae823b1a4444d41058e8a18c2037c7551955008e0378691020a0aec15c8db905f604740e6897b00462d2208ec5750ae61a44082806f0576208c36f82fb0c0a14ec6a685f50ade27c423383630652395c3fb80c31d5e39dc18b81571b5a39f408e836902821cca08ec3bb02393a6633d87eb8ac21faa70bc5ef0c15050670b81411a1926be4d78b9b006539f60b8815709c939d695c800492f71a4415c82fb1cea182c4bd85eb1a9939d634882b9010a0aec30286ed0a764cac3bf4e4b8bde14ea17dc69105720aec30782fb0bde17ac14c4d578e8e39f26a6c2b905760bec14c48ed877a31520ecc3171aad04160ec84e9020a1a446a6813111d612fc38b88d511da271c00089c109e626f2716c809000213e44e04d4d83b21fdc3488d4d1c5a1f6c2e9837d195535363488d4d1c5b235438c8e889a9b07643fb87db06f224e2601cec909de13ec62a4be7a11e3dfc15090f6938701d40bb41d993861a440ec878f0fee23543b48d4d0d22001446a4b61824a24b24e1c1d90d221d9c46a49a78aae269a0ecc1d90fee270c476c691020a04c441888ed16930f4c7874aad8796125426149c3938600041be85d31299235e35982c6919f0c5c0c848cb870e15e446541d98fee07642e981909047233c5b0480f8aca1584670453b8d22392a07ac6890ac203d21b1c6910c1e014c72b41d983b21a44601860a83b314ec31b81d90fee1a44744871f0e3a0c5c307882307760d8a29dc1d90fee300c34882df084618dc72b8e770e3e0c5c46b853a83b31a442f58aad03b109960438b4883b317ac348860b0bd61a4408287670efe1b6c2fa87f70ce6099403786910c1e395c1dd80531cee0ca40ec81db0e3e1c4c0cd817109ba203c71687851d6d203e461880f17cd395e3488e991a8d0d863b483609c5b428c7c882a7224132561be837916092f9e59a8b3117ce36421b0c31d06c12f9e597855f1669244623185a090bf157c2d84265820a1fdc037869104ca0c4442f80050efe1bb45f38eb5192a2444002831116c200bc2f6921f1de615e42d08d9b1045325609181d898af02ac05b830696c3182c308871d1cee0f5a42fc69110be25fe17488cf8bda182a42fc6910dda1dfc3b492b88ff706547744361893225fa188c0c51c59099608281cc83ff0b4c16b82c6839b17ac3b3869103fd07161698290820b15d42b981050fee0992082c1050fee233a082c85f0ae61dec34881c5020a18dc18880e70df904163488573038a315c2aa856f0aea2d8442f81cd04020c9c19485d30e3e1c4c38e817102ae183c27183bb020907162b98c5710be07140e687f70aea15bc2aa877b0d221fec8ff80c51b2e4ae43918201065205c41b04c578aea15bc3bd87f71d5217ac3488e571856183a467c5750ae615bc467485f8aea1fdc037869117ce39d442f85750ae609963ed826506fa174c3aa485f8ade15cc2ba885f119f174c467485f8ba615cc2ba856f1046217c08e8e55192a315c1c1857d17f13a1e0578e869d8334ec18847738d2218dc3b94eb5818249323fdc0e90ff53abe00c81211df1200e69d88029d5317ac348860f0c161b7c2fa82c7075e0b4c1768e2d81660c1a3fbc21d18610d8631b86df0dde0d843fb4c318f224bc2611ccf3085a34025a4c3af0065041633988bb118621642a78b490d2e080c08284ab0012122c611838317792d262d887f796ba2d243fb4c2b875e27e417643618ce6230c2a785ab0afa1e147168c31207a0d846df4b5386ae332a49cc939181613ec60c493989f224e25a4c7230ce636fc45d885906da2d245a08e5316a51fde61587f71d8230ea618cc31185e1a9c8c642df85be17b474cc3af0c1d39d62b786910bd6395c30783af23e6351c176812d1ce9395e72b85f49ceb030c77c4e578d2217ac5a38e4b803600c46a34e2b81de04e2072c301057501be07287911c561a442ba813100de1dfa715c0e51c5607444c7483788ae20da715c6910f221dfc38a860f181e0012703c65f050d23b6261871b0c1d1d5647684fd0ea9233e1b48e4b1c36) (ReplayFast.packedGroup 6 0x9cc7834f9f8a3e08fc46b4f6d842e17625c0c37912eb0df45be47bd8abe158c50547bb86fa25d23dbc37306d6290217bc37106e6286a0c4c3791701023607980d1006a06940c4808d05364dd4993418981e61eec3db87bd24f600441f782f724f2062244dc89b07a93d3602680749e27182c1ea49b78a7e3c4a49bc573043e3aea47cc8f9126d154e39685528f93021c04287c89357122c27784ac91f323e44db89ab12e60a0c4c8c08701020214041808b1eda3d34216818513213cc63c78d3c85630ac4798492f8a2e24ba2ddc3cd0b753a5628b82788a6f10b433d8e950a6d25161ad8e4690af215c4a24f9d8e4e39a27cdc7690ad61dfa7ccc7130e3a18aa4b3c9671f393d5e7ab901703523ea27cbc283132d3d660d48f589e5f36e462b4e0b9c163cba41cc56310713e560d282089f23126411d475b8d361d6a7c7c71306413e2e349884e9f1319ec2b483869f0f319c2b18a569f0b38344b54c17982e15742ac8a42982f291c2b38c169c1f383c2b1855d190129262b08569149134262b0855b1a113e0e04280870fa93e0615c8f7f81b602527bec6771b3d3dde1ba8563070d3dd61e1896a9ee719fc6cf4f6f856e007a6bac67f1ae93dae92d886287030e044e74f6981ba11842404223844617527b1c5a509053d862ef85388007000c4f04f5f88f21bf27aec5cf02ed3d6e34785f1058d188639c86209eab3a7428f86f49123179c34c88909ea703ec3604cbb84f632ea7a8c241064128e651c88b49db33b641fc90988f4b006c3d24f4f86320c827a5c3091e8f1a5471a4f458d2a182a24ec49d006527ee1de85650d0a27ea76ec3fd108e00226e6cf451b9a3b727a2cf4504ea09cc8424f45a0ee09dc85c4f4380b2034c15f84d09bf31da46fc4f418e5a15ec8fd411381de078408940d78092035a3b8c559091a17841e1800b085a1dc279dc7af09f63832795c0530979235e2f888d69e533cec7948f2a9e7f15d426145bb892216ea79ec6b310e13cee0d88f2a9e7306c40d18f4a972b2ff41c18b949e6f0b6c14c4f358e4e159c1c34f2f9e5e3cf2796cf2d1e6d3cc679f8fa5034a3eca797cfaf034a3e8a796cf9f034a3eaa795cf5b03463d3a794c1a9203510ae21586d69e1700e4785433b807201b2137c26f04d60cec90d4f25806a0232790c35702f93c7607981389e3303cc0c54d8d9b1a0a42789c46713e10ece1d983d89e231d2c3284f0f8a321752785c27700d53c2626684fe87d70eac22a83ea9df300d40364ee98e5e1cb45cf4e3b88c238ea751c5710a32176a722d2230bb537663c585da85b307f48df423f847e0b64134498585ae4dbc8e540438086183a1a3c409068d1f066ec82630512391430645a988be16a219bc68d130907b634982b480b70cdc0f6805b0f813a7616e826e8a1b1e2c2864e478e7e3a72714c98b0066045c1914e01891613bc75148db862e236a6f1c12b0a3a13026ecc71b0512098c1db8e6683db0cdc0f681389b9304c455748738b12062c92e887291ef22a447b42558d9e0954005462d8be218b24fcc9f90d6a08f26dfc43904c136f61a5920c9b670dbc1c3484b8e460dbc2b4884a9b2b0d2c40d405d860201724fac7230ad20dcc6df48db869a236a1bfc4ef06fe19ca4f9c61b227527be0f9819693db486c13649eb806e03c40d180d103160bec03649d983de132c71549d788b635124e7c45507560fa214ac0f103be062a123c2950522091c11e49cd8b4e07943e3410182021b023e7c0370f9d270620880e30b6e11b24d6c0dd08c2025400e82ec930b17ac16342538ada094a423c859108d256e1bc8942927700044de482f80ca018c417491d8aea049470049038a3a2aba470c3f722c1237e00a85810afa275a428c58113791b562af84f9111510ae6b686a4883342fc1aec4d3218d0d1603280630e3a1c3c1a2430f86260d0200ac91d002a27d46f1830f135a0df44ad430f861e00544fa800106ba2702082cd950e99005646f800113820c3c20c864513d61a1421587910d2604144f68df7015a005400383c3139a1dfc0728575012910ae08289ed0002270418784190c8a27ac2ef872b12761a1c6d94419820a27b43958963110e04144f6830f085610644f58545127621442bc84b70d2e1b5446fce2913591b56349879106021bd220cc42b020a27b439586a51172469c36a88511bee02fc05d859f093210646cd895a90a300044e080630b5d1b562f58dd91c8e27ba215c10513da1cac35288b9234e216400089c1061e02fc05e806313b21b544f5842b0bd627bc36486a71b92405426991828dab221c08289ed0daa04144f685df00022704030841d00160f0c28e89cc8dab177c44383bb001510ae4ec89dd07760f344e680030aca3792082c105061d0dfe45d88591bc9041600089c10c7e1b5403280630e8a041438e8348861f240c46f830f017e02f4032837f13ea1cf4428863086ff0dfc4ad88e113e50dfe48189f3085627ac46f830f0d2e01940318de3062e1d1408289f5068a17c41a589ef135a0dfc774490391be0c3c313890312b60d346de490393e6237c00089c10c8227d4470c42b13d619fc18786970e5e1a9446087a70da20bbc4d6835713e60c3c34b867f0d4a23043d386d105c2019403081028857237c215863b139d10ae46f85e9061e02fc05e842b0d89237e18780bf017a))) (q (ReplayFast.packedGroup 6 0x8ec2bb50998952403284ac48f18c90f1625480450789421e1a6908689431da4390849f8942127a849c21f0ae6075224fc49f00650ed629f854703a907661da81d895d713bc27c8aeaa11f0d5c1cd508b88d6168a843c317068517462ed81f70ba142162ad85e70d3214da448c72b1121420623d86f899a333446938d0309d633aa17dc29505f641c283fc68f0bf20a3c163507d8c8e391a2e0c0850b8141e62658f1ca0ef15a42b28a6899eb454c4f990c88b1b159467a4437886e1632839c375163516362b5858d04fd206606080af03ea206475a5071806e0344035407d80fa0afc94e506d8d2a19143088eb712952d9e342868916cd211e27691f5108e0ff24a9c5df12a541ae1478248890b119424250038c7638d2234c46905d93e1e35e88709ce33adc738465b8846177434b865b047a2ffa69bcd370fe1262605b89888887239c2214d37a4f63c72473c379070628aa2cbcf870ace157c52e422d89321ff4116859705110b364738c9085930b3416490aa89bf126469b885309bd3fd638984e29d93100c71949ef8e261c6438f8ec884a309444f785d895b72b6c1314107820e06726bec5611af904a61bc8c068233046409480329e4b077c7924dc78d0a371a151c731054536462768d909f631d0c7fa49eb83be27aa4e6c03b139938c62308e309e8701f47a149f98d1627e25cdc02d17353d960748fb084471e4c111447788ee3d923eec79120050d561aa87dc9f5304cc7d44eff8d223bfa316c63d0c590c36074830c9df3032c77c41ed860207b24ebc4c913ad0a560d182949303141c4c040e58d26039279ec68b1e7941a60fc9236a0cb037443b40778e4e01da5a3c68b168d35363498d4c9bbb19e46ee49ff8d0627fa73dc6891cf5351e3488d46973700645cd4dd5824a37524e4c575139110fe2ac843e9f2b036443b40a581b202922cdc5470b353c960668f949e3b079c78e4f23853e3c921ecc051075e0f621f2c71107c93c368328f2307f20fd47865065a2e645541fd8f16947315841e184f9147123ae09588eaa0c315843428386929314744a4425d8d26097282ece1704d53d7e3c883050d2219147af505b8402121a4d8c5791115121e24389b0a0af1cb427c855f23f5043e320810ea0a7124c48e4d918abe3642828c697096d242634086ce91bb1cc435088dd121122de39388b6a09f14649044d6f9ade1a926e3c5651b8d088e2b982229ca713ec729504b8d4241262ef86209fb70dcc1af4ebd8a1e13924fdc4fb13f520ce32088329a671e447ed4d318cee3af2697cd2f1a621a9c6994d2f8d361a846974fb188ca3ec2823c6790d0e2cea151c5e7054520561ba808b0ad2205415650458e4a1c9c65650438d123dda81fc285047a0b6c36346cd8b961b3265accb50ba940f632186910c150d9e1b390aaa0770d3c40d503986421c4c3b0486f885a21bc33150378bbe3de2624c68d189140d690290338e264bfa817c8ab0cda1882814c31925fd409e28a8d98a04313cc4d8501f89d63f2a80ec40b07a9406e18b8720a02f103c23e50158f223132082c48b0e5a041274ec1e1041118a63148e9ca027404c50c836b142d404e1b8836d147d40461ba83731669403e1ba836f16552b6e0cb819d03f6098256ccad9201e0ef456d500f87862b6232cc6450969028e27f88630cb2496c3f883e9014e028c104500d88b6169c26483e91ed613fa805c83d0f5a0fa4051806ca013118417649cd87f627349648fb2a00f03c43e750058506390a6f4c78f06ae08a46f450038d2637e2800c8ad1fad066607d8198994f013c6534ffb86260c9a25dc77d09762f965f283269fef1e3c6264ff58a26138a101c6350d2e080a7f9ccc117193fc61428fed88d227c27f5c58f0325383670686029fd313e46cf41d78d26075a7f3c36f1b3d3f9687590a704e63cca626c76718991f7629387410ec51ade35b87dc9fc7262c1934fe1927e18327bcc3c3001539b62f4863b1cd93dc61a6881a8f470c5c3d14f65844e21326bdc37306d6291a535c56714d50a8604384671af50a761508f791eca0a747b84d078ef20e72677ccef0b02341a2cdc1fb0b353f7e0fd921e9fbb083c1634ded9aba179c6f64fdb86020e727ecc6930901095633f85df04a90ece34585f5076608f2475c50911d512ee1e583d30976335208dc31b02360c9a721c6771c853f5e34a860e9fab1a6c33b86ce8f8312d43e04fd3a1ce0ccc8094fd1870630627e7c71311453f362778fca91eb1a3c7ad82b50d2e23d27e5c48b07863f262b284aa8eef006408d87769f8f04cc1934fbd81aa3ef2150cfc721e20a848424fc7854e0a7c83c4fc58ef6076a186c2d70dc60c324fbc753003a27da7e1c05104c93f0627984f918c53efe6ca851e9f7b0b1494e4fbb8d1e0aea6c2c1e51b093ed60748fb49f73119c2a382ec9f6b0b5c96f4fb381a201b2703c2cb1c0d3ec637184849e17034c7854faf80c203840634fad83c60b0c30c4fab85b611a433486c89f531c7c193408f811e076a791d15d07ee3c8a794cc8d09f231a26ddcf291b752e565ca8b9307062fea5cac37d06f22dfa0c4cb9506fa062264acc95160e0e0c58b4fa797220e0c5fc4fa58bbe188a4c4c31d1311064e2b781928a7700c4121853b07b91e8607787a090730dcc41c462d8e7a1acc3164fa3801e0fa27d0d08f2192) (q (ReplayFast.packedGroup 6 0xdd459645538cf6154a2d5c36b06de295226ccfcd18a9135e3b783c309aa1c04381888d09b1002e2b283c314721c04381888d001513566e388b487cb24e460942a98be20aa2144c55914d5095645d8d62805b00b47494213981a304c5ba8c0b0e5e28e20cfc36d06d62cb20cbc6810d0a330a0c6c12b098504f61e18254820b000424f8dbf006502f6000813c815b3de44c38fca80c7000409689be80c31e3c6ac40038e9a35b44844001928e000c000835921e900060018001128e0056293903480030004001894706b20c8426b8579031a214400a402187ee4332001c003128e018c030810500420a2400a89190e5a13cc3a688bb10b202b410e83e5021604943548916815b041414480150042000c48c84f30e5a1d3445d8859015a042c09588f2815b041414480150042000c48c84f3033e251c1ab806300c205ec000851d122900860828003128e0084114850f042635c4769891f12ca2492010c94706ae02f40018917002a0414001806309f2157c0568021137a16bc10089b0815b02b40cb4345891622da185c6950aa10a268798020833f251c1ab880d002a000c0318061122e24643de872d0e9a22ec46188590a9e1aa40858175040216c20cbc72f121902b64a3834b015904160018926815b0d1487f40658e3e3fd2010c2130007000c4e380650042000c4a38229101243dc08240658042000c4a3806300c2005403284c71daa14a481088091176157c2458859095a042c1ab817a80cb000c49d80210006251c00080ad002a38b44a383570ea2230422088bb10b21cbc404855f032e12b4244870500ca15e48fd40658002019403184e70e86271412c86210f0a431a0cbc8090216377c10086d50af2063419140bd8a121352056c82f129900863ae89468007251c41780ad0006144c274894706ae373c8798015004225e44a1897d0ea222ec42c86a90216160405e40218006144c8798015032e1604010419787062552010c0030a2602b47cc84e90042155487991fb002902f600180ad09d2251c1ab80210aaa43cc00a806300c2416c0ba4003a1e6251c1ab8dcf017a000c03185af128e40cc4b040bd928e20bc4a38357033e042c030806302fa08046e780210aaa43cc00a819713aa02f44f086a910b221f42d840bd928e0d5c6e7819713aa25a40cf810b00c2018c0be82010042155487980150b5e15e42d5887d10b212b42448fb113fa096405e4197928e0d5c0cf810b00c2018c0be82011b9e00842aa90f3002a065c2d785790b5621fc45e8751115e25420cbcf99040201940319137218a3ffc445833309a62552010d0f71b9e008205fd051064d009609888a30e3e3cfa010c94706ae0c2c879802521fa008205dc40f2191008605f80bb00ca00842d08321032e1c7c14488df218e09cc846459f807a015a185c59f128e01841ab830b1d99167e01290f30b3e43f405f80bb00c200840b281710646065c38f85a10512237c782459fa1e600940018061128e0d5c78140039daa000a185c201128e018c030830b07cb0d5c0ba435184e23bda185c201061605ac43d8061081e3c1a185c94700c60184790402580c600942d7418d80c60632012c025128e0194031835107ca181205ec0652189009687980bf0176167c24c90fd00422b6c01280bd128e37dc1ab8399137902f68798015128e0194030851306ae372c05684f912f20e0c4a840ad932a25a2012c947017a02b43bc8dfd004a0c2c1ab839c804b02fc012868f05d143fe4a38df700ca018c1a583e51b3526561c18994a1fb251c1ab880ca1f71a3c16350f3a1e643de1ab8946a1e7148c879480d928e018c030821d101943d629290f3928e018c030822902f943c62b58ff693cb15b44f250518e3e130a6b8c0631ae238cc2bc9050a1db1a3c3bf4ed3925e3b4a875c72b21d5259603185af0af225924adc67b120d251e4ad834d128d43ae33b86991add121e2798486a1d31cbc48350e58ad220a2871c51d21c3482486fc71f1145435e04f806ca123491c78e4ed38a4611d47694a398d0a28e2769c061083e191476950898ace437a7b0c6851ec1181603185130c09373e28e812b033d256e6e78947928e0df44ad49bd80c60184289817c901b048c0ba41059bbe042c000806300c205f409184e90a1e20344de856702090dfe2b3837e91e7246447989170ace26aa4b7c96f21113fe67fc911d099a44924b7c61b2121251e86b896f10360e0c4a34e639ac6177c73150df89de3792773c2771dcd436e095892ca0a3019482889ca89ab04ac26a50d7869a251c1c1896e925f15c44974f998e5a1cbc4aa4f2786da0dbc5134e8d86da0dbc1c18a1491c33c9c47091768c631c7438987190e3e18c47468f98833f01840cf4a1b86da0dbc50d4d8d847a0a1416d8d8c9c1b0efc7064d1b960a0dd4514475d8256263a28dc647079a146c3ae87790ef6346a34ec69d0d9d43462ba84c4a19f037c0b78f4d098942ee34c86ce91931c3c388851b11913db670b826c9eaf012c03a4f498a1e3db24b3cf4912cd21d604188749e933d5c0d881a31e9142e611e82f8a16b14a4859c7ff22950b2e037837d0fb50afe15f911d059643ba15fc2bf058a43ea858c547243d42a66e285d8a14b10bc311449d8e8e138c71987170e3e1272851c7250e4e3392850c6930f05355e28b8571098912766ab849c8477) (ReplayFast.packedGroup 6 0x297a6b6c50b1ad916f60448450844716f42018222835b06b42274d6d893235662c5898c996b356465a8bb09ab313e42798bac97b72f6c27c8bb8931315a44c44a4d8aca29326aac5690aca29f24c4c565131133262b28cc88d8b277c5d082dd0d8933c66788fc899df2ecc2778bc099b73adc66ac5e91cc22e82666c17f01f205f2664c56914fd1b1623286c499870f3472c4cb782560c9a65ac4ef177d32c647989dd164b045c1934995932a0dc41b58b2496932d246cf4a6b9e5a3ce47ac90188cab0c5432a49a194d626825b4cc8d0abe31a253cc56514f12c663958b6891d333bc2be88e893bb1c7418c831b101a277253dce3b083929e62b48a78949b15a453d491392262c6452f4a21949a28841b78b24949b0dd41b68a4c995b2ce4510837114c12ce61b9837516712ed65eb84f9176924562468914995334d41914c1586da2fe2606c5651715302e2b08565176130265ec855f176d04b61908329025a21ea031c063064d2c16604837106d62c12604cb7306da2c1a5e1c5691785301e2b28cc8920704ac4814c05a08e36c464b4bf1824e21ea5e1c56114692ea62b08a92974b15942b48a2e941715945054ba18e86369a5bac569146d10861ed842096d31cb43978bc296931a2433d8b688427162c1094b45993a19f459c4b378ae223aa58ec6890cf62d12083c74b020d2c661ba8b3695d72bac1b5837116512bae59e836d18012b866498bdb06ee30f256fc37506e62a8229ec3150a792b6e1b7836d140929be27a84fb199929ae1b58371164529a63c8839d073e085436a4a4582ca05ac1cf49e19b1e2782520c4910bd2366a0a2c1451d79127e3448b3c84c3127c1304a2d8ac2159466d4a1b9c8a05fa505c569141527f634a82ba93c309ac16a82b492bf2bac4af44859aaa12124eac50b083d1cce308860b0e661c7402983268def3b2437b49d19b1e3f724e4c3cd1c6d271e60a84f3183127167e08c7509de319a4dfcb5d09f239424dec9d114ed26c607c832684df0b54137491386e20dcc50f44219226035c21049a1966e0db45fd499596720db45fe4947a026251c1b78375162d264e1148eba84a7094c2338262931700c4148456d82f205f402589a084c7124c2b68adb01f6098a4c4c55b14e9261e0578e8a92fb01440ed497986e629124b4c76909261c824b2c5af048925861dd8de492bf2b7c2798ae092ab0dc459049518f1e1df42da86f2929b32dc2778cac928f0dcc80949439e5612fa49cd1ff0bb5155e39485570afa47ea48fc379158d20562c09056893b052424e46058d1220522c7c56b0bb617542c7860492330eec012482b878635ca1f2c947020f1eec3ae8106842712442b889770a0a32d2083c919020e1eec4a5821310560e0c6068c0507ca159c342882906ea37a458c482b94d229bc520882b0aca1a144148de91435084e48c8383020e252c3dd8919123e19cc45d8c0d180a159c49c8b191bd2084a49cc3751bc1247e397895092331eec4a58ba50eba28b45ce8567129a18ba415cd8314d118be342882889af10e411e41098f1e042210ec23f0c5d041e083875d0f75065e3c9895e820f251c10e84d7020e065c415891f020e087426b8197105613bc1c184e900de2e7c26fc56b09bd20ae2748c05127213bc2b58c0709bf162c26f4197a08a20ac33988bb032e250c6588a690cfe41dc6d94197995a29bc0cb8f34905730346028c11148219fc2b386b0843b041c2b7882b09d21eec10e812306ae076c2e7817e905720ac48c891f12871ca426a482b9056041a49dc35711a1247e1c18b9c90573034602882b09d213bc49c8c07043e048c2c5883b10ce3da42ec482b96ea0a2639784d4820f251c083894b0512247c1c187bb1296041c49d882a923f3034608867f105120ae144891f0e5e0e0c6068f731821041e4a587bb020e250c1b78a69105624f4536410792962534397810706de254653484d514dd041e4a5894d0e5e1d3445d88590f7630145208c090cce042c0d583570646041c3289030929b2dd41b78a2c92972d4c3dd491fa08a2ea45d2891f1325135e26b894797560e0c60949278216263a26bc7bb260622ec49384d712760e0c4a1c93d127124ee49e806e89af135c1c18dc71809249e606891987062e92144c289123229a2492cdb31175247e5ce85591741135e5ce84d7175124662b3855d1951209e35d86bd018d1eee3dd88271711245e2b9821f10ce07542e7906902ed209e3dd838317e114f6141853c8a731c9429c453d885a123c0c288270a7924560c291aa8f6f04ac4ac45ab8f6e16ac5f8490d8aae3d020cfc19f17e20dc458c41098aea413c0928519043e175408481d48b831cb448340db81b60262000c0010b8121d60008874893b000424e44a18002128224fc001093d0466000811891e7000483648df8002262246cc0011ce122be0008fe2915b000480042a180020a82118c001046112ee00084ba8d6f000435b48a3800249fa446c0011f85222e0008fb4848b00041224883800222b243fc0011c51073600081cc90fb000458e4265800209921b0c00106c121ee000898a90f300045a448518002335218ec001063920be00089c8901b00044a5480980024f023dec00111051d4600088788dab000446c462180024782063c001018d181600091a88067000401945af8002467a17bc2f714aa)))) (q (q (ReplayFast.packedGroup 6 0x16e47798ebe902b05dc64980d68fd71a7c07f47038ae6086e10f85230246076c0ea8d53043605dc6498073012d1a7e2b9821f024a14644a481d521a2354c1e9821b13851366601885909b21c0a34ec76f0e5e1a9445d85f31172154e001888710d6154c39787230d3a13bc7ba8c768d3b10fc1878b948be7000c39786a51176221c435855318d23bdc39786a51176221c4b583bb0bc2318c46084411b5e15cc10f87231d76148c637812303aa354c0bb8073064e2b2c38f83130e3a21ec74d88b318d6123c63283b90c62151c209884c8aa715cc10f904f024a1464496848903aa43440c083bb12d646ac641443f923231da001c003138a154c21f8c6718ea1cbc3a688bb10b2399462c443f800610fc479872f1339160e3b6874d1186153c46087a703422b8434e86cf0dae2a8442f869f01aa0b9c499893519a910fe3978003138a1d3446087a71186153c3f585530b061dbc3b688bb10b2198440a810b11da31540e4843f077a080463984510ade17ca476c74d1186153c46087a7117621640d0874b004639944cc48158d5223b46cd45838ede1db40d0874b18c6268c4cf8c530046160c63745538fd6000c4e2881518ce31d42a9872f0e9a22ec42c876f1356042c6498a2d982a2cd240ac72f000620544ce88f39d32318a40ac7eb0e5e000c4e2874d1182110409188f319262054649876f0e9a22ec42c8de509160eec1938fe1062618ec3ab8a2c992736e408d83270e3a316e18c880d1fad23ce58d811b11b2024403983d100a9236634a89a5110623cc46c8c6f159618ec74d8c6a8fd7000c3f58c928e0731a463b8e6518b5136642c88871dee1c0c26c4ef79d86314a649c72f138a319c26a8c8c902b2fd41b68b308fd7000c4e2872f102a1fac634899d8cf63bda3f5c74d117619e43f58918902b000c4e2876f133a31a440a8c76933b1cbc3a688bb0e4622e448c830f01fd24666e38c6280071cbc0019195133a258a001c8790e5e1d3445d88870006323448c896a8007000c7f48e9918ed22d645a899d9c6e0eec829888710d625ac4ce4003800643824cec9c911ff323463b88ff1905000e28e872f0e9626747f8802319261a6c0014ff19fd232324cec72f0e9a230c2a788bb0cc21dbc3b6899c8b071a7490e86cf0dae16c42c18ff0933b15d409281c90402076c044891908a126664cc899d18be07244848efb0dae07942d48ff18d3e49527f4c72f123235ca7f1c3cd023d3f7674d8c7881db1da42b580ec9f970ddc5624fc986ee30727e3c56509613f0e43d83209f831d6c50c4cd58abe217c8fd81e524a5090631d8ba119aa09047444aa195a22b2c5508abd06da3bda570cc6f15d62b8266dc63b19b53ed67c48a3e93770ae44dd82ba9f5b324c8d28fad14c90a8e12c82a29e7f1c8c5048ad11e7e2a825a4c3cb10f5188e2f3825907ce188a516c995145a2d227d8c64500450c0e34980b1060627be4f782b49f333e6412584d5165d3eb62b186b09f3313545654cbb997643aa7bbc56119b92cf674a89068cef19f433b8b3c95c32cf4570867d1ded3dce054914c9ed3241c7be867d1679244e4898c051e6a297a766c9ef064d0b3e245872f059d21f66dc86950c161c7443e4e778ac243a250ec37306e22872198cecd1b7d0b3e2f3875707ce188c19882ce90fb39dc43e4f599b72046c4794ab78ad22adc5194f4986e60dac5144a1586e60dc450a4f419662296463a8f3f8cfa3dda79dc689164d047e08f88ad1fae1c747e3400b89f2002a79cc78f21013c8e0658f22921b13cc48648918cee224243cc8790049277e31d89de998719146614ba18c762e82796c5931e91232632388c8973700bc5cd4f2b8e46428a046c1e901193c867f882c69e0f1c941af4f0580b249aa6f6c6a71bd93bde2af8fe890e707ac4394e358c7238d2437c67b10dd3b5616a905c9da703547d6453b803614ea29bc55b0a6d37762b28ddc977f36e425d48ad9b7222b2539c561177d26f64de84f909e629ca521ca4306de41ca521ca4306da2872487c90f06ea0db4527497986de2852487cb2706de288a1c7c38f12f23a82381c76f1e761c0c4874b1b96362cbc1b68bf296370dc41b58b1a960f28ac1ba8b0694bb404452e4ecd96620dd452c430f8bc20c3a5b9cb7306de28aa75eca5d06de2fe2750c38f17e921e66d48878861f122c1878ea09d2b3a4c59d836d17fd3a4e1b8836b164d3a2e597837514ad39c67388b3b06ea298a738c37106e6288a730c4d5072d38b67168bff06de298a728c37d16ed39163a688bb110e3b0a716c37306d6293a129c26305d2030c69a82529c531d3c02983dc89671c843a784b31cad1c2e5ca86871929129e6cf90e923250f1e1e3870a86831c8c2f08d73094e0d026fecbb906ee307a53eccdd0ac629f25d7cbaf0ace15645194baf975e15745174df794be158c6464de9946e15745e54ddf94be15746414dcf8ac22f5247bc69b11ed36fe6318f3514b136c65d2837d180d369e84a8c62951715a42ad8a8a975315a45d443c7879e0f1c08c85af1d292b6e391835f120e19ac380872d0e5e17f45e04a0795b6281c1ba8a9e9b371dbc4724a1f943e292c1ba8b22943f0db41b78a1e9ae335c4525837317f5294663b89ab18d128966cd8a5106da28926cdc36f06ea2ca26c1ca9506e6324a547ca8f06e632326b8c36b06de) (q (ReplayFast.packedGroup 6 0x15a1dac7230aca0e1a159cc670cf6158448341578b2e2662014c0030e5e00a46028157191a15844d08d9e82af1cbc0ab8dfb128e163a0abc72f24163e6448240298e5e055c6fd858f02ae000c6b8872f0e9a22ec73085090051055e001872f2416055c1598b690b1d0ace0ab86790006482c091872f0e9a367c7c288bb0aaa0eec443883100aa1354381415780061cbc1598b9480ab144c0918ccb1d12015438f87130e3a055c45742b38e9a22ec443876d024617842fe83bb19963a2438f87130e3a39144a5851302ae01544578085010202ac05b87e905650156048807300a9055e27184dd0772055c1da93a08b2f072477d83bd08a207942cf88e28b1f19ec6cf4553843e048c43381d51aa617cc7ae42cd843e15cc0918867059a075221fc12b023d10860768123126e245a014c723025600a2198c02302360c9c04885b910fa220c38983191abe193c060897b1ba10bde2c78de4859f146487042cd81ae3b1213ccaad017e0f4c428400386fa000a0d5c67b13e905fe537894c81ff15c428c817f098a103421f40038e5e000c16681ab01fe09e435288bb10b20b3c21086770662154c2cb8f351cca0bda2cbcc6f165e1d6c565455394ca3f0450444878ab2296a210c2cf18061cbc35286950842121c2f4860f0776154c2b3837f18fa0e3c7be45538d4a23043d384bf9faa31ba243c8c10882165c25f44218e5e1a9445d885914b2295c7328a54859f1cbc35288c1088222ec42c8523090e154c33b8331059e18ec6038421120e3a2c27789ab03723e4a167c677059e3cd43388adf1d362ce22a9c69520060b3c2b3885f097f31f47ee8acc895b36e46e1832107920f4443d448794b2295c5328a090d3a13bc31d8f4714320c24173912284f3146486d85710256047c13c8aad1f5223e442842cf98de31ac74d8aca81ff1cbc25f82cd035611dc601874d1176000c1678e09077603fc2a9885921120c3e1c18a3e859f1cbc601874d1182110445d81ad061e0b3c598867d06610b3e397874d117221844608441090e159c2568d9f05ee0b3c65644ad8cfa2d141678b2c861f1cbc601874d11762164076830f0b2e318c63c8567095a1d5c0858ffa8b2f230422088bb10b21cbc24385672112163e4d583bb0216129e49f8fd688ef1a443c7852308ea191440a8783094e365c62b83071b0e11dc2c78dc4897f06ac34882cd0a3204ac13c87171e61129e348878f0a4611d432287831b2e3ad462b831123fe3ebc1f0443f8ae21464262817f219e286a0d6ca09054629820d5c43f18ee06b4634800314be159c39784ef0e9a22ec42c89ab11821e9c1668723122606ac7ea8c9889131a6c36741ab94be03b4641886b1f1206ac727443f8e5e178433c86a5117606b40018723087e0c9c18988b30912129a21fc72f0cf21a9445d81ad000610fc253cea11b7d10fe39781ad0216000c35288bb10b2301c4d5843e8913122c21fc679180e0e5c483430f9d7e369a0d6c2cd000614640958571097e131486d872f0776122439186a51ae622ec52f8ddf190621ac3308f890cf610b40d691aa82ff146413c817f02f6125c10b814a859b0c3c8ca80030e5e1c8c3a688bb118222e4461844110c20b3421f8597094e3d0431189070cfa19dc50c8b2f165a0dfc16783bb1c122d12311ce8b14ba364417b44a780061cbc18791950e9a0b3421f859711821104253838f0c463df463e46239cb631e41518acc89b30eec45644a7859a000c397830f087e165c4ad8597232a1d3445d8859094e0c9c38e839712c23f5a253c597232a1d3445d8859021626ac1cb448798a631ac3118aca887f04ac6fd867b094e251c08fcbbf1b72047c1938aad07a621ea166c72f061e465421f874d1176221c1668c5518ee1ebc63142cd800610fc2cb872f061e465424384a7059a16048fd44878e5e46543a684d9117510fe397830f00060a06243919518ea315463b8a590cf210fc1404487825623b48ca848711b123b670789e5077635cc6fb48d98cf6129a243c74d1186153c21f8d7d191910fe3a688bb110e3b0c2d5430f861e000c39787230d4a22ec4608441090e271421f88d918fa3d0434a8acd20063f7246cc5970e5e1a94461854f1182110445d885910be3da442c859710be19c47458a5d0d523cfc73d81c90366286242fcdb910be0c9c38e831b18b5217e0858127022e26ac46c443f8b2e1cbc40a867b087d20566dc8cb0890f0c3c001872f12063f8c6618e0f0cee10fe4a38906861f000c39787230d4a22ec3f589c50b2e20547c4872f0fd6271435288bb087e1cbc3f589c50b2e205435288bb10b20c3c6468a5103661604243430f8b2e271439786a5117622e4391830f072d205635288b911761c8c52c8a5f061e295a3f5c6a5117621ac391812b0a3a240c47f80299ff600a234eca0914ca3a6c53040298bc2221c459896b091200a22a9c38317e9000e39780030aa61a743f5867b0aca241a2dcc7690ae6008c34a83270efe0244457887d1c4a1c7c2dc83af1de517ce0918573043e076c29188148aa71cbc2f986a5117222ec2b285528e073bdc634469d800615cc10f872f0e961dbc35288bb10b21a7434f87eb0e06300c011812303b607546a985cf02ee217c4768c7d16621d6c56648ed91762164732819e90bf15cc08d8327012222b438f871906320eec1328de70956) (ReplayFast.packedGroup 6 0x3a5415983b5a1d20ddc79d42b38212000c74a872f16761a24483419f8212000c0cf83b51ce20acc54c84bf0ace157467190db1a2112fe6a790e88567042400183b5033e1cbc15986a51176221c6a7857f0aaa12fc2c18fc90ace110a2c1c12b0a3213141dd854d1f9515fe0018109076a136673890e8897f288c2b3855d169a436c5aa43b580060e0c62082b30e5e1a9445d8123033e087c1c1886701121974084800309b1067e39782b30d4a23142c381090006067c1da8a9916c63484102932d15fd0ed625f83b506ee293c2b18c3a897f1a1c1bb8b26876b39c439784be833f0acc001819f0212000c1da82b289b32c9c4988ac4876b3a4c3978d4f076a241c26ac5651eed0ed66a78e930e5e1a9445d865d0dc243a468484931baa02247e5838312622c9a159c003192e0424602800302121cbc1da82b318da159426a84ef18f6100473884bf8d4a22f478342b380060424397851921b62cdc166805705650ed63978c910ac22cf2159ce71120d090627d81ac82130df408480030e5e298c2b482410d2a0acc21f8c6d076a31ec28784df190e12fc3408ca1102a396c62e8c9d09f6358c3d481ac897f38b448343b58e5e0c0e27782f7917e0bda159c2410212000c53185690e5e324421f8c6d09f21d3445d885905660c9c716871d06320ed47eb868119420c0c43b8d4c848304240018a630ad2325c3428a630e5e1c8c12086a48963221c42c85fd0e0a12ba120c8bb1b662ffa0cfc377188104261be84b1033e1d2c1558003033e482c63685650212328434084b10a1e1cbc64b83c30246424c4838ab113c622ec64e8241064e41a438f89e68963000c0cf920b18da042465089b5136606843978c9109f2157c3a688c111861e9c2a786811212072477d86d70b520b140f29254833f000c63d819f192212c434f8c6d09de159433988bb10b20bda258c00318f6067c648872f192e0b3c636828989de13520cfc003021232844da89b303421cbc279874d1182230c3d3854f03923bec340890903ca1b5c2bf82c524a90426001872f0e9604249058c6d0512067c49b8c9718ba13ec26a42898e5e000c3a58109241631b464884f909aa325c40a80228213000c3a58c7b0962067c49b8109192e31b466782888963000c64884898ac213cc2c08dea890f173c76f42b38216049c08b84d9096106b6333800902160eec5f240558ace121a014c8491951000e00180290566015420081ad16da1cbc4838003005201544a384018a1e087c2b9812310ce075406b817720d2143c41d858b13ee1d62159c37d000600a42008489166e301c15944898052000c02a894708031e3c287821f0ae6048c49b85d50b16245a0d6cb371b6101561be8054833f24dc0114055800600a40d6874b05560154603819f05650aae2878123084221f47448c930c9e245c38f8d58835b067c02a82b3180e00a40018055033e19ec39781ad0d4a19ec15541ad8ae6087c287878f0baa162c3aa90e8833f015400180290a1e1cbc200819f035a137c1cb85ab09f61d3445d88c110b21e9c7ea81b2835b122420080290e5e03b43528e5b0eda22ec460923d088206b41b78bf717fa10b46ae419f891210043b68815234a1cbc0cf86a48913100402a872f12c6221c1cb8f751ae1100600180290a1e087c6d7812310ce0244200811b192622bc4568917075e20ea200c0030052143c210876d00aa2ac4155c8bb110e067c6378f7519310906330821f0246219c044876f0eda20ec211844c836731bc62f8e531911067e46087a70911015e2b4855b14b501560148b37000500a6001802900aa015c4a3819f137e34a4874419f833e13f45ae90e90aaa23aa0cfc12b11d615548748d4f13022c7202bc0550052000c90582ab0366090402b819e83670154014800324160aac39781b285572c6c27c8a2d06d6255202ac37d055601546fd82b38e5e256a155c0550052000c39782b306e61a9445d88c1110e1104155840114ee13ec7ba8a6d151e283c40a8cdb1b063a6c548440189f20e5a159c74b0e5e0aac3ed86a5117623044438441056613e47ba8ad11e52205466d8d831d36323a159c72f072e0aae274812b12da0eec21f8d731ae101561be80290006482c091874b0fb6324c794872f1056000c905872f134a35cc1dd8054848319ec73b41b38d4a0acc45d867b0769067e1bb8c1880530df401440578cf6159487440298e5e015c33d80291bf6251c6cf40298cf6000c397920b0e9a22ec0148d9f076a158463340298e5e015c001920b0cf600a4550874d1182110445d86610e961dbc58d81b315d63a6c4ca8241033e160c1de8b3508a20aac21541b380461a4428982410c8a265412c8f6d21cd015e02b872f0e461d3445d81b307063ed20d9c0571bf600a4397874d1176230c2a788c10f4e2164330800305361db4200858f097e1db46fd8ebd0b56055c0e483bd036612c225fc43f097d163e21f8e4b0eda37ec2c78d4d0b5602246e9458f887e0e5a200c72f0e9a2304220881519b61a747f38abd17fa3a6c7d64057800600a4397874b0342482c091832719261c7418c874d1fae22ec46088c3077610f43d3854f0772216433d8e110cc21c8c1c38e1105361db402b80091902055c2de8d4c8773048c193871919261a542b7877f00461e5202bc76f0eda319c6298efb0392100422881e5006a))) (q (ReplayFast.packedGroup 6 0x100646d836485ef0054680875d002a33a42458a9d06ae0bdc25689af16de0dd41dc810b06510ee63ae8ce90ace22da17bc01506ae1fd41dc82f715390ee6085920d06cb23c462742f78eba33a42458c4f0ace0dbc45b409b81fe1d7404d82f719d22074198c93d1a490bde3ae9207127a0ace1598cb9195e13ac65f42b3856622242768cf68567201466e409b86ae026c49e847d2281026e1ab82ab05660cc417b850f06520c2c5b78a9d024e11f404d8d9c86630d5c1558a9d19d2159c3938303237626bc32783290e86143c6928153189e0dbc46584e686070aac17bc93d0a510ace1558cc719d234ac1e083570ca20f5489842ab843640d2140cf0307ee44da120c48b111e22da116c2e70c09086e1ab83290f1a29120abc72706ca10ec1e085fd0e0a35da07fcca31942055c27480ff06b620cc64e80a911fa086c648822d18f613ac2c08c6d22a2240c2cc422d992214bc83e877b192e2b4c46e85a70afa41648a38c8701ce08b210dc35b0f1640e20d6d02f121106ae1e184b081ff055c62e835b01fe324427b8c6d02560ca207fc35b09d21e2c67c81bb23e231ec2768c6d025603fa0abc15706b6149c41981aa82af055c3c5835b0a4a1d8439e81ab91fa3dca0abcc5d1922298c2b1847d02ae0d6c1949141228a04ac28a863918da31ec64e83bd07ce211a0abcc5d192e0efc1ad8329225604ac1ea41258ed215bc6f341098ac2156c2b48a8681eb15a42ad8a4681db15a4525406f94ae15746324003800601bc05f8a3b0ad2042400180f500de2e5c05f8a3b06e61ca49818907117619d4344868110b22c445f5843f01da20545db8bcf04822e9a084c00300de2f7c5cb80bf14760dcc2b4862e81eb000c0378b97017e28ec5ec82050212049458880f5176e13e434489f481eb08140928b1106e604ac07a8157178903d63918981174e13f407a4125887e2edc27c81250ce5055e10284f320420496461854f03910426001806f172e02fc5ef8bd90d0a28ec2b18373105102fe05f806f000604242ad8565179e2d845db410980de000c05f874b024a055c0848bde82af01bc0018b970d0a1ca4483836b170504960378003017e15cc5e2812502ae2edc277867311762164732821b174d04960378003178a02fc3948bdf05120b3c5db40bf800601bc05f8beb17b22e5c3408125178a482c5db84f9084d049634084f3084d02fe001806f17b202fc9058bb70e96002c5ef8023000601bc05f920b176e2f640058bdf1812048c649828116221a2441440bf80de000c5e2848917b101de34886450c2101be0d5800300de01dc09280bf0e9604245d241ab800619ec0d5872905ed06ae0378077017e1d2c084c2ab080101de084812500062e9403b410980ee159403b8555017e01bc2a984e9043e148c09181db03aa1d2c6d78331021204940018b8b17720ee4584410980ee049405f806f00061d2c23b8023174901de2108125017e000c08482b300ee2c4c4144077800601bc05f81250842042423b82b30cf606ac03b8b8d14622e7c27d89f482131a5433d81ad02120c0c518837313ea241c27d8b1920063ba2181c72d060504267208108835b2eb40d685c085ef067c483410982120bdc5c641ab97162eb45178b9d09ea06aa210c0bf00de000c3a5821f0ae6048c2a981d503b636bc274852300460cc45898b050d610ee61758d30824b02fc037800302ae049486d867b10520d062b4855b1465055e905869e817f000c03780bf02ae2e94001806f017e055c1a0856517650d06091806f000602fc0ab8c0d0e521a9445c832706260d041bc8b7682af15543b5876f0e46146486d812b098a0eec1678de912d619ac55b411f8ad228aa084cb8b09de2e3205fc11f00de000c0ab81090cf6143c05f8b9306e60dc451b8b0f08422f8455a869b05de388a0abc11f000619ec0ab86b1120e2b6c677872d07862eb20abc00302ae2e4c1b58b7e82af047c00180bf8e5235cc1e180be823f01bc00185190ae204ac26283bb166e19ec56d82cf033d02fe5c5836b16ed01be00180bf00de302c43c8bc280df042408f80bf00061d2c0ab8cb500de0a041598695102a336c5ed8bb519762242140cb050246324a0abc6730006055c5c8836b16f9055e0018157033d06b65c58373145d055e45d8859023e02fc001874b160a1a540ab836b16ee06b41dc8b7a82af02fc0018b0502461d2c649829b0342230c2a788c10f4e22ec42c86610eda047c5c5802302ad047e08480bf0006047c092c43f0565047e0018125023e2c1205fc003017e302c5e1920b024a29cc3968281155e279427483bb1f0a373a140c5611c41067e7a48b72817f19ec41480bf0006067c14042b3942a2c1a140c28106e628d451b800b145d0a065c88b9300162e2a0cfc0bf000604ac0cf850912da3d241dd8b930e5235ca0cfc0031e9239043f58280817f02fc084c67b105102fe001810906d602fc5bb8b7d00162dfa05fc1230aea02fc1dd920b00061ca435290e31ae6230c8c98bc117aa153c6be410997262e440058b8b24162e3472084f3116a3e141df8b8880070acc084819f000612fc6aa90db151512fe0918383097e159460e44bf92ee1a7a084c003097e2ea408443b594fa157c2b38a928213042400184bf1ce20ed425f800302122cec34484d8897f000c0cf82b310f21352159c1090006) (q (ReplayFast.packedGroup 6 0x48f433690051d362e1a1a3c66b032212d4327822506122c6435288bb118222f43d3840d068e15744de440d8e4634a44a38671081a19dc6cf453d813614f233bc68115f6410c554453d8a7a2aaa06dc0db07b61be2338c95f15fa2bbc2758ae685d70bac54f466b80060642206ca11140a466c504434798920d1c206818e8abb1c8c69489c519a21a047ed453d95f2284c2ae8af91602284c5778abb0a7a2b22333c377189d163e20b841d08c2163a0d6c6990bce06b2328c6890d022dc22cfcd690b3e39ca07bc0f70c1d188e6ed84ae88631a0c393838508620d1467f8c29200a34022ffccd319ce0f9c659455399fa33943548d2284c7312c1bb8be884a7094c37d82628aa30a3c29643cb836633c46fe41198796046207bc74f01ed135e2a9855084af095c04280bd09ae00ca2fec72306be241c335870119f60f0c2fe45f78bee19fc3438b288bef2c8c3418c4289df271c27784f91849167e028859e8be72fe42af8bf28b832e047d345a99a763ce22acc0030b510ece1d98559167d16f666386a7198915661d985588b73331c2168cbc82f717ac124817a86ff110c279856306fe06422d4cc9b06fa2f8a2bfcca306e62a721f0c0310afd09565ca870b1b62095214bc29707c10f4e1e98b488b3f35a404b80af243d165e67583451a05165667486a719cd108667484211841163e07184828b071a043428d2c8aff17dc19945639fe60e0c6608bf48ab30dcc513455396ce13ec200c685080115463428689168514be6d8819109e61eec27a872911c914b67c082b488031a245a5406f8802335c2ae8a8080ab015403742558322062473e825489eb064427d84f39caa0de472844d59f2e2502262cc490d1a09946c644bf943a3a2a1d9c37506e2299a1d1c0bd0d6636221cfc7250bfd0cce3458b4704790c161328b470765071634086850d122d920a1cc5107062fba046c357098a023204ec73504b237b2046cb53127a0d5c04e808c81373c9c8078a52811b023446d809a811b026c903808c81fb0e7c273408d811a0c1432784f2811b263c1ab83210c620e8c04d8357060a1d743a184f506421c7c26a81271efe0c642f480fd0c6a12fc2968e570c0e099401581c505fe0be4413814309ce07ec31a82d708fa40b47fe8f011ef6430c82a83330119071616b8e3d038a1f8a296ce271b8113d61828651060a13ce23e84f287470d5c19483050eba13d4327835701360c8438f871313da3bb429685510ef212fc1d1452d88fa0f5456c916089eb0d5c190871f01361d0c1cd84bf82ca0534271439f82a61372182c09b240e365427a852d0f220d5c1cf875d060a026c2978595097d14be29783230e3e1c4c988452f829a059427244f58a5a0d5c180801f14d112fe2bb82a511620f941ea86e711c10c16296830506ae026c74384bf08fe11b4230875d0aee00a47c844d9864e1c747a244d585aa274a25fc6e908f912262c985910da90bde17b8df2873b1ce412c839c890b109c5804439890a208a1cec42d1bd9024e077809284f312ec13c409b96a61d7404d421d8d66087446b42a98d660aa2181cfd30d590bde4b3827314d50ace125860485031c7c24a8119064d089611f8629066d0856477828082f7312413287d481370bdc159879106ae026c0bd839e81370d5c04d82b30f2231343458d9525fe263c38e831b0632049c7b7887f0606089411482150d6e08f421c857686071e4434586bf07461b7c0e2825685670aac1ab84bf060614ba12bc2c704ae021c05e406986b23e3c034418f831e375c76d82752105063e85b8ee720e9026e1ab84c5013505ee1ab832102f61c4c0c784d48137026c159839d02f70d5c3c883230e26063c0bd439d86ae0acc27a822502ca085442184d885670d5c04d8791073a0d5c04d84890dde0acc297c93d0ffe4502159c35705660ca2296c357104905ee906893d073e14a410a817a89eb30c404d448986ae026c3c88329148a40d21dccee507f243521dac3571a650ace04d8791148903fe7ab832880430084772409b81fe122404d893d076a0acc07f890f131e042c5b686b1153a3404674848b077105ee6d6817a813703fc1c5874b013512261ab8303206a24f424486512169122697f83190e261c641ab84891b8513ce1ab914489131a5417c805110ee3dfc41680b113dd03fe07f82f786ae131207fc0ff05ee122226ac22902ca42ca244c3570e9624f485a42f781fe1d2c24482290ffe3c441ab8329021634a43cb82f71a0e27f46e08b6d07761ca46cf874d1ace290a17bc48901fe1d2c788864f06ae0ca4112812706420c6438e871310360bd417b88010c6912261ab80ff09aa0d5c3a5852907360e7c3bc848889b308a485944d58f260e7a262c3290096058403a80e1211d1226194812706420c6440d83e1091202bc04a82f8897f24f423e448982fa20641f0402180424352106c0d1041912162968e4888ef44d470c8f00884f10b457c4281850244b207fc93d01fd0bde7bf83571b861a5417b8e4d1e6e0ae2210c283169d10062b3855915190bde1ab8dc30d2a0bfc1eb83af10ee393485c40ff86ae0aac07f85290ffe1a6c8a68485228103fe29487ff1a4e340c2c09149130e47448a0409b81fe0bdc04d433185ae1b0a17bc33105ee108420043318eba0bdc2108ce91a0213ac198442189d240d217bc2f7002a) (ReplayFast.packedGroup 6 0xc8410180bd01da0c9c1908db90e961d9c2f58c490cb20464259836300a647cc38885f51ee205440b58697074638fc2724213811a03947af87f284070d3400141ad8a5a1fcc05882988233312402986951b72154408c40ed817a36e40768fd70e3a17b42f786d5064d03b605e80ed01ef02341ab84ac81db02f47b88003096a17ac076863b087e1d2c0c680f7017a3d14076843f0e960eec0018225035a1c7c38982030af203f41bf41ad8ece045c0298f451b7241ac36a82650e9e189c2fa40f7817a3d14076863b087e1d2c4ac80f7031b13d43dd40f792b202f47a28003044a0ca419387130e3e03b421f83bb0e96080c1bf85790e061372076c0bd1e8a1a546dc874b0c9e0c2c1e883c9069a22bc29686d5051e000a05ec74b01ee174c0918ccb06ae03b419380030d7e018c38f87190e260c6c62484b50d1a20340bf84c51b1a193c02881850ade02f435d89f0830b1dfc0ed821f0f2905fe77f802280c71c742f685ef00c503de7b880f682f71e3c7cd40db813234ec06d41438dba16742fa40f781da1d2c01640f589f60022076cf83003e000a016c02d01ee050c0bd808d01da03d474693031176221c3ae8a4302fe002c49e8b2082ff0f0c2a640f581da4c0c45d88870e521a1448380f507060d045d28bc30f26084a07ac0f51492061424c858b0f26142c1098545131a2932076c729143e03b4483817f07061a24587417b940e05ec3ae8a0a830b15a450b40ed81da0e0c5ba417f8d122c8a0bdc729120e1a1412840f7805a050c07b817f02f63a344148383174905ee046818502f62db20bfc7290d4a230422088bb005a050c07b81c502fe1c8c0c2818d035a0e1c34f890f054628820e2c08d073e4bfa0d6c08d1a52305c28584de831b19ec79d4185811a31241e483d110f64bfa0bfca0b140e0234414866702f7277497f4143928e3254221868921c903de09584bb11d5031634582a8805b031401680f70322026c7958b670b1a0e242a58143131e24f4085855307062f1c5dd901f17b9050e2c68c45184230a41e1848b124e12ba07bc75d02f500b6062809b005a0c6c18c871d01ee16340bd808d131e0d5c49e839f101a27740858c490c1e19442068d2f028606b43bc866511ee0d120bdc0c5032103de016871d0e3e0f4c307877d031903160bf8255030a263c016810b04621ca4389817b01ee07140624185927a34a20bdc08d0e5205ec06285551a5229e44c98184818b4c0c45d80c5105105ee98188bb10b21dac200817b1c021c1434484af07862d4212ac23102fe1c2c4a38db11051094e34586b30c7e0182128c689154d05fe118802d0e3e1d740958d9302fd071633a82a9038905fe4a3870b02fe20a2118c02d06360c6438e823104a202341ab839f101a2774624860f16da13bc3bc8d3e84a300b4118800318920eec1bf423188621d7400141858d4a23042208185120e29345058ba5209633220c2c69f140e28848258a2482ff2f0c1c18a48805b2c94016417b8d4a380445d8689110e3de45a8402d805a4bfc0c8402d996e0c9c01692ff024e08c46d892ff0006042c093817b030a05fc123c63f043906ae6e6823482ff1ca40bf840109ae19da0c2c947038a20a20bfc947105105ee3b38c490d1a12d480182251c9a12cc0bd82650c4e3e1c12340f78d4a22ec6a78907018b290c0d58a1e817b0cdc2fa8291018a27c2016d2ff064e1d2401680bd01ee251c12a40f7a5fe03da0b1d0ad20f609cc77740f78cd61d240168327017a1da42f58c490e4212cc1908659189212d420284090d1a17ac0b1834704a2213421b80f6817b1da40998969017a094a07bc543207d00b697f80f7064e1d2465b802d024e05fc00185591a9e0614768417f8ece02f4199402d864e1d2432583090cd61d9c7148127017a1c84016826d064207144a3815102c605ac0b38989060610740c885fd02fd03de97f83270e9204ac335876701ed06165bc853d030a1572199c721094600b437d83328e731a0435644a1851e3c8207bc68d0bd603da21cc4390dba3c32124c88304921282121c243110602dc1354735885a30d238bc6910c8a1e0a381c15f09cd1c06509808b15551bfe0d38ee304e23bd2373c5f10c691b5608b812700651b0e651842d191506562b781950eed1afe18c8e888ccb48f41c387270dfe33a42108664804b2b8c012430b895a193c18546b18d5a34a46cf8fe70bc229fc0058a9a8d5b30f4621800b183d1a7e68d836d12f11a765f98bf914722fea33ec259185d156e2b4855b151919be31d8f468bc330f41b78a948b2f30941b78a82873f18ec318431584960e7a131c3010d2602347af864513fa21dc308418584c62e1c51e8bd3030a21a47ba42638b2e178418a82628bc30f0c2f08c4b185230d412c8e2f1bba1dc444284c921490c5618a87270bce19bc436837d1916245453346799e9e09b2131c263193d19b61e18f608b2f165c5e3873717d1165e39c873b19fd13be6948b1909dd10c67c183d3189110363368aee868b340469284eb19d106b632881ad1a020d1467441ad8ca2165c0d6840d0862339a277c7230cf213bc4de89250d4919e63a688c10f4e241c5128a212176243a33bc74d117621644d586891b8e2d42336c671068a2b9a333c6810d122aa22aec00317da199c65141ad962a06b45b5440d85ce1a6436888a91156))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c09a42f98df60bb487882e885eb147c31486f8816302c43fc42eb88ca1b1a159d0bf08b6431a154c9b906f2265a151c4d5140504ce9068747062e12444c18133243606fa14cc6390ebd09ae56b83791591094e129920c84a30f441e48251101906fe2f68747063a06fc01942518292094446f826a84a31d1c12842918d02127a140ceb50622168a133cba104ce18ec20b89db093a2032021c6911daa010c29d826a84ff17ac3488e4b1a8e183c017830484e3179c29b425d8d061a8412e42658c8e0d52130c68304bb368c74042578ad230ca12ac72520c1046e34587670ae211d428b892f0732046a129c7410f121d840a990868437086c1a94251863e1fda126c7250aca19b2123c6a10cad08f63928d4084771a3c71b9053123a0f3c38d84a10b5d04be3b390ec8123024409741d98ece076479e40c18182030c364422b9fa22ec2112c687062906b697f8bf1131d067e1c18ac681eb0f0407a412586fa0d02072c2e101c9016e7b8805b005a023c5ca411f835a26ea06cc58501b104361e184ae80b73dc408f802d00b60dcc221405b805a047c086811f005a000c0cf822b00b60e5c4a3868f0e5e1a9446087a7088222ec330874b0ede1db44b982251802412c5fe85f111ea08fc1478281024a0f1c5fc8795121237e434b8bf7139624341c74225805a047c001819f0456016c1cb89470d1e1cbc35288c30a9e230421e88bb0cc2221c3b38f3117f208942d5823b048e2ff211dc72f0d4a22ec44386611186153c460843d044a16ac4b989470882278c82483bb0d2e41fc1408de280b71cbc35288bb110e1dbc3b68003078627ec144800b1ef2001c30184b10b563af42f185e5049a016c086c36f11cd016e38389470d1e1cbc35288b9104222ec330876f0eda28fc4b88bfd03720434129844f00b6300432d82711add08ae504836f1579047e3178569023e0df41bc8a28823f00b408f862f0ad20c3a08fc685005a047c41442198eba2b9210bc08b085a3e320f6c2e70565065e08584b082a3232428d411d8dba0472093c63b0d89041610b8104822f1cc46f640d9891e14da016cb530456045c04780d906f64c0c45d8729005a1d741ab898f25fe0c6449e8d291052049c68382e1085634a439186ad0bc236cc0058a7e824f06b417c411784562d4c08b8697127a00b406c8d950e52023c3ae8685024e0b846b786ad0d620e0c5ed4127931e0d5c7dd87970735045e5a9874b011e00b406c893d032e0bfc83f8d9505ea41fc347808d131e4bfc0a88117024e1c4c38e82b92172021413286d50c6a10d432584830b1e05a420d4197805a41fc34780d91b2a023c3a58fbb056a08fc0a8c08d131e4bfc08b812704ae096c389871d063608f444689ad0c6a192c20d40e586ae065a06cc02d01b2054407281ed05b601743cb8ecc82a30c043c886930df22d4c0728ca7131d036601680d90ece1e4412e815103da0a3c15b82810fba0234072828d043240542aa83010d264c0c461854f1182110445d86610e521c8c342882904a21a5c35984b700ba08043cb832709820c4c274850711d2177c30f88b3099e16c42cb40d981ca0c0480a87910d26036437c85c9131d036604680e503da0a3410c90150d2e1ad433484b70af2017406c879710ea0c9c38f81cf047509462aa80890f221be42e4844d064e108c38e823c843311d442a86b500ba08643a8423186024282115cd950eba24f40168b53260623043d3808f046209541bd822b04c2212c12842619faa310212ac231011e1a3c12a822b04c2212c1c18a3684c34c0c46087a7011e30dc60d890909f2263c97f85570d2e045c093831904ae30b212ac7390d020e0c5f042519faa2a62118c30103da039411f825b011e09441c18231156909460478ac304630d5c081422b9536212c62142278ece1a3c69c42258d0a254c112402d9b2a00b2112c56109fa3bec1df8ec30afa16042258d8b07f9085e041808704fd00b600f874b131e048c01642139f2a21dc83290a884070bbc17541ff84ca09820dfc14906850486090897c835b013c0d641b3834e1bfc76b412f8aea00640978d68830b1684488846b0df105fe1b4860a82a31e4418080e51f2a0e8209dc63b1cb904963a5842b05c20aec15a80890b9e08fc2288e7f1b99046e3c981bf0bb6174411586b68233158c3dd83e7031102fe10b82270d6d02f63c786ef03fe24e2047c0bd01ee03b42e980bd1b7203b40318fd70e96046c43c86bf101a0634076874b017a36e4031817f1d1221f408d8fd70d7e20343278713017e089443c87290ce622ec46088b910b21e9c8d3808f0f2a049431a869712121e1c0d9408f8ce622ec42c83bb011e042c7e384f2811f15cc33988c10f4e22ec42c874b017e046c6dc86bf101a1c6438f83bb0d2a087c0c2808f181e17d434b86bb104e24242408feb1e5a0f2a076c119062e02f46dc871d1fae0f4c07689dd011a0eec09d810b0e9614ba09dc0bd02321c640768db913ba1c747a28fd707a60c5c04680030406379c3a583bb0e3e1c4c19481510aee084c09d84dd06fd04ee0af813a842715e429f821284071a5436d86ed0bea303c15d4151817a03b408c83171b72277438e8fd7011a000c1e9871f0e263fdc0a8820309ba15e44db8213896e1a5c2fa420387761d2c1bf415187761d2c287837e823302f407683270426) (q (ReplayFast.packedGroup 6 0x432c16290ae8083010406580cd036a3b7a020c0b10082431409c8fef02d20eec0d085a51dbe430c2e590411d3a106c3f84139876201060208fef027210c40c2d025016216941fd8ef90f620fbc7928428827301047f780f9034207e40e09041088a43040a78edf139a42c486340fd87de078c1044041827202c446881a101fa210402090be81fb068405885a523d20fbc78e8e9d204a07048204041874e0fd402085a513ae0fb41f489cf2186431c30980a708ba43042df90cb20821f4c14d830d215e0a7c7d590aa8163048c00987f3218602c407e8edf02cb104c86440fd9ece01e486180fd08c20e6c85e80b107e6004c02c8ef901961eac963925b2192103c86290bf13ae431c24186e50dde1bac36e90af21960b1422e929d1a8a0774263818481fb03f40b283b182a643120b2c39b217a43040b284451ecd059686080b1218642fc22a839b217a004c07e814f1dbe00ec02c807f07e602040b281a10396071c820902501a23ecc4e681df0f56431c30c846303fa0af406340fda182430c05883f300263fbc864840f0826431485f8edf099a0ec40db80fc87630e6c85e803b01620fcc2228f670396071c820902521223eca1cdc0b121860b2e20290c883af118c7024139899a42fa007d25b24da0fa4007813883a3132485f416580261fca07ec7f31ecd02c6165843502ca03f485e80130fe63d9c05890c282cb430c1008165002638541d8839b03a211f40eb884e873703f41cd90bc88374b1c3848ef8876303f485e81c707373d9c058c013088a3a1c05888a32181059616580fd217a04ac294816502d2410476f83b1059605a41cd43b180760344263801300da1eac92d90c308da42fc15987e0873703f438442cb82560e6c86287ff011a1e8c165439b873610dc1cd80131b321e248e890c28737431c1cd8d990f1211f4861439b8e96431407e90bd07620e6c82043b182c2053476f8fef07f6132c094439b81fa42f42d3839b217d03f60098053217e03f41d890c5088e431c264841a888f0ec407e8437a186118c4888efd03fa15b21d8c12b01fa14a41ea90c308fa190c86440fd8256004c72b83b1218611b47c780fc886b0594820441b82520fe420d417d9e9a05f2218c14f1dbd10a60a69040883b3dac280441b80ea3b7a206c3f9036d08361fc84cd036f0e0477c41b582c241020ccc05f217d04de4298fee81e70e4410640e981e6053c7f740e78332409206ec14d1fdd03260d290248027004c861407d8f0a432a01ac15d1fdd004e07480e3215e3b7c0098f0b20dd004e01a90cb01c6039c82080dd1ece03a485787ab002601f476f805900f20acc769407d9dbe00fc86285b721921b7480b403f87f242fa009c0e72082078c3d692af01ce410406e8f6701d242bc0098fb7026e41ba009c40d218a1eb495787ab24b600d486580e301ba3d9c073904101d242bc06480af083642fc0da807d080a42f44eb90c7002600fc83740138342069481280fb002501f63d692af258e3b7c02c841d14f6167433490ab00fa3c8c15981a50a8e40920dac0e901ba3d9c0718edf006a432c3d883ef01ce410470981b51dda10a20dac6dd068e11f434085a50f8e06d40db8656885303a485780dd1ece038c76f87ad255e106c20692c700b2039c82080c9199a10a4855807d1e460acc0d081a50d824092214c035219602cc33492b91c76171c68a90bd15b21a544bf441ba18242fc3d580e31dbe016406e8f6700f2039c82080e9215e1154769440d81ce41040f1840c882f34d4812440da17e1ec41f787ab24da038c76f805901ce410406e8f6701d242bc064840d08aa0acc86085b7082e131c26d8fef1e3a066c81244178b6e166c8128391102110363d580791da5102617f81531fdd00d607490af01c63b7c02c80dd1ece00d403c80e7208242fc22e8409218a0fe47d98ed30f55102685f845d01d242bc16280e301ba3d9c0648409081a01e476f803502063c12206c0e72082079486385b7130d10260739041081207940f090c709b63fba204d0bf08ba03a485782c501c63b7c06e8f67006a01e40648f0501c603a408144019c2e397a1c2c7250cfe0e121c6c78907190ff61fe802d101e10a4694410f86b2043c04643fd87fa174c69443fd98160e0c1be85f287b31a0441c43cf98960f3c1bc8c9e87a7313473a877e84c702347ac826283db1c940f643cf989636541c18be8879703443ce43c7811a1eea1d1c34d03210e7e66b83bd19790e6e26483f513ae210420a8502871f1cac731437f8a6621ca181c51506050da63c58cde86c71cf432642998e7a0a621a3c08d18be0de4608412982520d1a1a9c5731fed0d1e0468c54868b3b6484f434396ae0b9457b43418cf63572199cc6106f2304a18fc69102f50c76348860f244620fc37c431980be01fc22a929c862b138c272849923d9031606285d303b10c462ba8aaf1d4e434424b859e843b1b6c36c41d9805a000a062c21d03b203142f887450ece406a062c7450be21f243598493018a17c43b3907f0122259210ec21d0bf617c479e86b311ae08fc31f83110aea04c462686e102e21b9c7e2871107b2130a188c5750c6a1c444a184bd0f4a20ba187cd1917a6096457c423d891608f2185c66f01190ab63928689110e19741c3854d088e0ab2182c24b15750c0e39f876285ff49b492d84d308b6) (ReplayFast.packedGroup 6 0x3edc0d890c3218a039c0fe80930c3a03ea049c7f102c901c686280411f6e024c76f80cb217e0fe477c8071204a06a48038183218603e485e407181263b7c86290bf07f23be43d884150f5a0eb43d5925b0846040c86380411f6e151c861859d00e242f426384a9074e35141f18501078a11741c740938082024c85e81532185024e85f90c502aa3fbc1fa8092814f1b748654093a17e01047db84a9040200f470980ef099a06f40dc8d45014e024a0dcc4a9107a210492084150f3613fc2b08449037216b20dec9d923d6275a0dac423020601047db90c5019a07940d885a7218608240a987f1217a4a6c0de41039dbe032c035d0c1218601047db8edf006e004c230806b08fe0fcc03687ab24b60b2c0e390c480d743140208fb71dbe00dc0da806b0f56496c08181c7837a42f2081c46100820ebc2ce8e3b155e071c23a81031bde226a0e3c0131c6243220dacedf0026071c0da8e311f41071e86280411f6e00dc85e83fb00da1eac0e0d25b037b275c85f41b582063e820d7c38100d9040e76f906f00261b2c37786dd215e040c86580d3058a3c2c3d9881f254e0bcc7b3829b15c5061683782a7215e430c0c290c9080a1bbc23e4185a0de0a9c8578089037a004c0c282d3053602341834185a186101c23a8184834b1f1481241858536022400981851d9606f20c2cedf20de42bc08181ae825b004c43b8087075e04b20c1c0411f6e06a407887ab002207a40c5417d88c202ec366416d9fde037410081379fde01040bc90bf13820d72088c01308da106206ec0411f6e03bc0d8803d02223aba03cd0bf08c2004c70a80dd026e3b7c20889c1090211fc86380791ece012404b811504b504de06e90bf00823edc03380d102da1eac3d883ef02fa06840d88f67135a41942a38709218e0bfc09b417d88c2004c0be80bb08fd05f62d285b704120794863416d81a201047db803700ce1184009907100da0fcc24090c90dde040a06ed0bf040201047db902501e2068c0ef80dd1dbe00dc068816d0fe21fbc963925d00da062c07c870882db080485f80dd1dbe03440208fb7006e40940ef81a309d2118421180130412169423f83f3080601b44f590bd0f564b1c4d3925b24da059478e87e11fde07f415940dda04a118402080130822270423f90c70b8603747b3804903aa025207dc0411f6e068c07890c501f61e6c76f815321790596009846100823edc3f2816d02ca42bc404836682cb077c00988a302c2432c85f81df00f6017c22e8fbc82c30b5c03e90ae82a70ebc0268407123503ee0208fb72186034480390bd0b3a42fc29583f913d503e6295859c81cf080402084e902f101f606a853080f311842d2801301ce41042e581f310ea0af40f890c500f2021c07c80cf215e222c03e40f98992116c02f929d1d3e4a6c29589d70b3a42f2073c07908b6017c0208fb70026079406681b10f3a082415e87f1114649ec0fc8fef09a638aa06ec0411f6e00f403c845b00be169407881eb0352032486285cb2082033479287d30f3a1fbc14d82bd24ba062c0b6852b04fa40244c590aa819301047db80f108b61324439852b0b3a42f4023c9d71cf21e6a01ac4c909a600d48624041808242fa01dc03b1f65010606490bd0082004c3f98f67008e02c622290c0808f004c02087f31ece430c02390c5016216940738fef099a037415985bf208203e47a9902481f334dc79240e7808e431406490bd07ea01040a78edf1df21eac92d89d7218e04040c240dd8082011c86280c9217a0fd405885a5099a1f8442091e9084a3c7481280fb0d82431c0f785890a560672064c047218a010405885a5217e430c8328f670192430406e80e71dbe3be420687b1099213341f790c71fde16fc0fe90411e4a105a073c0dd217e032486084550082430c8328f67008e431405885a5080e053c0b08fef2082133406681b50252069441d84e50b26039a06ed0bf2186011c86283f901f9032686190bf008e43149118edf07f2430c9118edf075e38ec02090651ece42fc0298ef90f620fbc20a80c9094a395c1ee84050969032602390c5008202c42d28f0909fe3fbc26480f9029a431c36090251e4a4102023d0c3008e42fc05880410b96170c2db9041218e037485e805320ca12e47b381530a1e14947f784d31cae47cc726802b03fe016c0ce80c91509037605885cb208216dc86381691dbe034485f83f7007601b420487aa808f148c0584041a186037485e80411ece072c82081c7204a077c05881a10b4a011c76f803b01a208243f880e9a58e013e384806c808f42fc06e90bd074e05a4862805f00823d9c0e59041038e40940ef807b009e068405880131c2a025c08a81650c4a35fc8e3906f2156431c023823313ae20f4074832e82cb169400990af01aa08243f8929b13ae431c2318165090103760208f67039641040e3902503be013c0d080b12186037407ed2231dbd037685f85a51c2a034410487f1258e41bc19d8f0b07f242bc86286250305010686180dd208205f476f8041217a02c470a80fd218a12e4201818307aa181c86440fd819606842d290bf07f23be407e87b081bb010485e81a10162070481280dd03ce430c2df85cb218e431483c87d724ba3c6429585330b3a43020bec17d218506d60f08e9d099a003c3f6417d808242f40098169080e053c0b0817c8273))) (q (ReplayFast.packedGroup 6 0x3d9c0ae816c801b431401f886300823edc0008011217a12a42d381d1001a13fa01fc011217a07040004035807e013c76f90bf006a0002027c03f0002013c85f84c901764312027c06700221c2400890bd000242fc05082bd005e430422b88650c260b0c857804f0dc60baa027d0cb0d46432401d8346807f02840208fb7002242f4022802f218200fc76f90bf0e1206ba01fc02f2182004485e83a9000201047db803f07e6104485f9099218900fe01f8fef002242f40008579005e01047db804f01e240948348853217e1c3409483f500f1013e164803f1fde0b0c8578085009e01aa03cc15d2189013e01790c10002115c0208fb711163d940fc85a5204a068c1bf403f802242f40208fb700023abc01f8edf01ba3d9c2e780411f6e03bc01790c108ae0fcc01e90be807f47a43d880a100823edc00890bd008a019c027403b8dde1b7409c401184020104008922302e900469118011204a00ec29590688077488c76f8011204a016401d802f2182000422b81e500fe42fc01f80790b020f2a01fd2230022409403c802f21820eac01f92231dbe4324068805907e600ec000845703ca01fc1e583192696169494d93c307e210cc35380a708f901e60fc808300260af4063846500d70b4486540119dbe03440208fb700b200ec01790c10002115c0f2807f0a660bec14a87e7002213443f682bd040e0e2c17190af10263e8201fc03b007e431403c9025010601ec0fc806b005e4304000845703ca01047db801300b200dc068806d0f561ec492d86151b0a0fbc15e8209018e119486590bf0756273c1f5857b0d5610ca03dc00100823edc7f7807b1dbe00dc068806d0f560bfc85f407b807e4314201820102da3d9c8328137025214242878515203a008c23e4079807e4314000802f218201047db80f10a6627ac14a8edf0fca49ec0ae8fef026a42fa01fc03b000207940208fb70b4e03f401b8fb325921f1a01dc0411f6e06840d890651ecd000601790c10002115485f4001a18601e48628001007e3b7c01d9223217900ee03c90c5000200361fa90be8003003486581e300f24314863802f218201fc0208fb7002601ec76f803701a23ecc01d87ad0f620b0c16492af07de42bc000807d03f63d9c81282af2186068c80388a1217901ee00690cb00f2431c10080410026025c0cc807b0592024c0004097a18e01e41008041019a03548618f67215e0204445809383fa05e203dc00d2196078c01790c100fe4d2c95786190fda01ec03ec1e300823edc0d890c30f3201f4103829b215e0e2c186403b80b2025a006c03b1ece01047db81b1019a003485e82d103c600bc860807f217e017c9a592af030a1e6201dc00d217a431c0098e1501260fcc861846300762282049c2d103c600bc860807f00823edc0498edf00b200dc0688097a4d23eca049c00d217a431c0098e152186118c450840700773f648e3847e801b066401790c100fe01e486281e305a200ec76f800d019a01ee8618f6704be4322006c02f218201fc0f182d100763b7c0208fb7253a4d2c440861d25561fb42228f670092096c06b81a1053601f43cd90af001a35fc70390aa807701641fd80d124d200ea03cd0c70026430c231807908fe16dc86140798176430a038c63d071901ae0ae8ede805f00bc861404784b6045406b402f808e410403c802e808f00bc0be90c2807b04d426987df108a1f82017c03d1ece01ac0248013012a01c486390c5217e01047db802f204a03c401e8f670342011c09690bc80d701c4863802f204a00f47b390c50846004c70a8edf00d6034c06890c3215e410423090bf07f201ec0d081cf01921ba47b1407b899201047db906500b642f4254841d13ad01c623380411f6e00bc81280f1007a3d9c862801300e242f403d8099012e035c0d0801d1dbe1e6c80382ed0f9a027c295879e80f701047db8071217a0114233802f204a03c403d803d1ece4314009829b0126007402482ed1cce3b7c837852b0ca601641fd89eb20820a8415e828d215608cc143880b066a0e9c85f409380e242f423380411f6e00bc81280f1007a3d9c8628013012a06843cd87cd0022024c82081cf01464ae4295818b013e079c3e78fef02aa3b7a049c0411f6e4314017902501e21e6c30e90c3012607f407340a38ca60684812804100260754150828d051642aa038c03d025a3d9a017d0c3007a3d9c21180131c2a118401790c700e2150405181a104b602541ed8edf00d6007406980d105d242bc820868f073247243fe40a380e2152401e8f67005e431c86280a3032607cc12d906520823b7c4e690bc814701c42a08041155e3854009803d1ece00bc8638461218a108c7db88a30146096c04a83db20ca3b7c035801d217a016c06982e909522a04857868f163e3e2c19640a380e200f47b3802f218e118486280870846070c3fd904103ca028c17480f91dbe034403540f98ca60af402480d700660a6c146822f20fe42ac143880702c1028e2d380411f6e0e941d790bd217e12a41fa84c9014501c601e8f67005e431c23090c500823edc4d689f105da070c85e90bf074a410425483f5201900be2a381fb1f7200bc90f403da18a01047db8089007a01c482080cd036206d486190c701f240942a3859d217a12a407d8fef022616940cd40fb8202219c0cd40f980e241040da90c70082) (q (ReplayFast.packedGroup 6 0xbe4049833d0429025e0c6818f0469024e1a6833e80f315c42b5857300ee1c5c03984391fda084c03c408380ee01f638b808c80f701dc348878f0dfa11ec2f586090e2e3fdc2b9856b0ae221dc615807987ae27f41f040778ece1a4446a80790c861914046807701da312402988cf064d01de03c8645011a1a443b380770bd61e3c30783af07ae15c46f38519017901e603b85eb0d22182403c8061063e3fb203cc6910bd618243b3878f1a7a3c4a03bc5f50dbe12d2039cf710bd63bfc046806b00db023c0c8406b8c861432033c3cf15de0f9c56e406384e625ba02fc30517c5013e3538b0080931c941c485390a96248a022c2590001010654283e714e100fe3a08e6e806f1e246cc4035806a00dc115403d8cf2000201ac03f19b2338401e802d0d0a2ec463383fd006a43a201fc08f19c100f66708d9518ce00f401a83fd0c5d00f60478cd8806f00dc10d8c668077177c112403786f2306201ac36b183100be009800d00ee3bfc72d869107a200bc01a80371f4205fc0a48242806f00d4017800d1dfe17bc72d8077002600dc6e6820f06721bda01bc02f128a023c0068e5b079e3bfc38a871b096a004c1378037016e02e450186c90d4e3f9201bc00d1cb63bfc38d871504de00d403b83d10e1e1c744418149069100d6017800d1dfe17bc387871d0e3601dc1e886911cb6004c1368dcd00763d7c3c88301003e00d444180c308e218844d884e6806b00ec009802f001a3bfc2f78e5b04da373438e8301096a007c14982fd0f223d7c03b869107a20f2401a870f011e251401b8cab018e3b2416c8147049100ee009802f001a3bfc2f78e5b04da37347d0807707a20f2401a871d1d12144c40a8c571d6a220c36a8395174500de01b8f6f055100de77f807707a2220c387871b027e1382017c513128a023c0068013096a01dc1e883c9006a00bc5558eff1256220c2f7841f08f23b24238895d028e0b643de81cd10ee27f201ac4751aa2107a017c08f128a00346618ae70aca1c9c77f84b51602396c1e785dd005e24ac1ba8063142500be353867b114a0a0c564400d811e251400680370c221df42dd8ae70aca1c9c25a8b01160600ec1e78699005e2aac4ff803515ad00de4a2808f096a00345808b0300760f3c34c85e7005e2aac01b83bb07a20f341e48ae70e4e00f401f87d9142500fe24c808f096a2c045cd856f11061f041b0818115761954564403d8aca0eec5808b030d32179c5558af9007a109c246908510de022438086af0af2060444c889f113a216c2c38535095e465c0858afd03a6088c10087cb15ad00ee4a2808f096a00345808b03006e004c3a189df027639b480185e917420b741e487750076126457c81270f7e275457e400d896a003400981271d5100ee12289d2801b00ec25a8945001900ee25a8013007e02a401d403f896a00bc00983091c7a0cc47df8fe48077449c7998277214d00be4a2808f096a004c75b8db71e8a1a541dd83d1079a17a41e789e1005e00ec43e852c807b26bc5808b03084e1a641ef8662807702244d7827b055e37345808b0315ce390c2b2889d0a6a1142017c6951d6e12d44dd4013928a023c0178013006f02140408db5010202146d2829d1281004e009803707a20f240b388ae806f004c0b38fe0806b183438e92fe80272514047803517420f3c000802f096a02a4009403580e6144c01a8407006e099c3188320806f01cc01a8f5104a209b201ac60d027617bc0df826c805f01dc77f83d108161c74719802f1362220a017c07708163bfc7198691011e25140428081057225040ad8be6802727cc8a9401183f63ee435b85f4801f2e3c6438e9b191100360478d2e80030004820800d02aa0004820800d217e3b7c00783f902b24312007c0411f6e00dc00881a1001e00bc86090bf0756000482081b720163d9c92081c303490046861800f00024104006802f218242fc0208fb702aa3b7c0ac90c5081a0fe47b389cf20ca210485e84150952016c280400f8002410400681f5217e131c00890c50992431c00790bf0022431426490c7000241042df90c28023000482081590019003e48890c2801b01047db8fef01de00bc86090bf08aa000482090c3001a42f42228f67001e3b7c384803d218e07dc2df81d7008a1f84420884523d21ed486b8e2a801f01047db80ef005e430422a80012082012412d80a502de068481290c503ce0fd4266879b001e1f32006cfef218642fc0009041002600347b380111dbe101c01d90c703de00d406790c9107e42ba01dc5bf08d900d6000904100223b7c0b790c5099a101c0208fb701de00bc860845500be01fc0098e2b1ab649ec864883f007642bc24087d108ca432a008c02f2182004410690c48023032c0208fb701de00bc86084550002410403f80130806172c23e846d0222431c0f78d5b00764322006cfef218600bc86090bf08aa000482080411f6e385483281c3039e40940f3800d215e488c76f803701a6004486284030b9611f43dc90c880230fe4266806d001e1eaa006d06500a218943784001a18600040f2802f218201047db8011217a011401a800d007e0fcc2088edf217e034403692c7063100fe01a80411f6e004485e8045005e4304000845703ca01fc0278f6700ce00fc76f805901d24a72033c0d1090d013e00890bd005e02c201fc00d0b9e) (ReplayFast.packedGroup 6 0x57c0b582750582096475c87a11d49014631b8e4b041d013e726820f036500e6029801d0046013436f804b0f1e1a44008899b011e18dc32180130b4a444c78a905f22da07c403990d304ea0b0484b892900723c12026c0110d22013402782df22d1013e026801d1e2e00440118643011e121402186370f1e1a4402686f90142004c02790d904e6426a027c0530046013402186370f1e1a4437c80a10022190c047848500a2004c2ec850f009e0f3a028d0dd04e64272027c64318461614035404d8046190c31b808f0086005c00980530022169411b86ef00a2013c8899119209a16e424281f1009a363c0d3404d80fe447488c80591d5a0afc87783cb0cbe068468e8ce90a660ef44238edd009a40aa027c0530026013c831878520cd013e0288011046e023c01186430026013c8b6848504ee426a027c0510046004411b8643011e18dc1e780130b4a07c4030917100e6434c13a804e80e7363c87c8f4307de03ca030c059079e169403f848504ee427416286a70796018468e406b8d4e3472030c1a10a661614611850f09ca253c811405180a6007401186ef0096004411b808f008618dc3218017002616947678f1b1e3e3c5477a81f1058a16e402884270cbe3bac6c781b280a301fc78d8ead14023474674879d0a660ef442381a11d8e3b74026cc23129e13a4272404b80963b3c06a8ef48097034c068904c808f011c22b845f22e1011e8b684592301010e00980530ae200442eb82370d220014798402b953a10b45464023802e008c28c86910e65008e348878f0026014c2ea8571002e1cca00ec0170026014c348878f003a182c72c87150e3a1c3c026882d0ae23c3a00ec78f003a1b743e1831d009624fa00ec01300a617640b481730651005e00980531b41004e00893a10f1e008c00280130b66379a009c013008e00449d080050c6e0304348878f00e6004c01580470c6e004406080170c8a010c2bc878f0dde023c1e785d1003a0142023c017002618dc322802b008615e4008908b272a023c1e78051008e00762b88b79003a0f9c8bc404780461e3c00893a1000a379a00ec3cf198e09c465e4013802e004c348878f003a008c00886910f1e030c02380611e8e32aa030c01127420014029802300ba025a023c02300221a443c786f51e8e0302015c643002e004c00893a10d221e3c00e80051cb6030404986f48047005c348878f00c2008c321802b04220a042db86fc8057008c3218061002e004c00886910f1e0a0400e80c10de9008e008802b1c72018400b80430af2014c348878f05021c5c011855b076601ac31b83cf0e62014403a81fd01821be42db8ff900ee011c2478c8a80ef0e446fa8e6880eb422c9ca86f880d7005c03082810d221e3c37a86fd08d616d41e940618f1e014c978402b808638fa00ecdc5272a188200bc013002e122403e40178056004400980170f1e0074021806b0b221a4472d8cab1f62200c04780610ab600443c780530146392c149880300d638e42c8869119563ec41d983cf014215e4135816308421cc47ce40618c8a1e3c070831d00c201d2015c6910f1e004472d8591003a32ac32285a900563d3403a860f00c3143c025871d1c66056c192402b8f1e007434886f900224e8472d85910d920b74002806b19561914047826b010600ac2d9821c8057063c0d9834507720fe41a8401d80224e843488005238d005e2c8859300221a443c787bd002e11ec2d486370df9005e2c885930f7a1a443c780c7056a0f4c16d85b50df1004e6dc8011274201840358013011a008c00b80ab00ea010c348878f18ae00ac00e820b00e71bd437c85b50f7100ae040802b002e18dc704800500e60f5c52080028027191423a801313a9018605c80b50b45010e021869700224e84348878f00c21bd437c85b5000a1ee2030c69700c2023479740438d2e1a443c7807700f2027c379807b014a029c31b869105ea0b540998042814f01dc34b808f00f2024c03d878f0d22027c3798637079e000430d9134814b1a5c3c78691013e1bcc31b806100f601dc047807901260f3c00885790b7a01441f382a50ae216cc2ca84ed226d01ee34b8077011e01e403d80930745028e2b885050bb5028616a8042813f01dc03c85b50dd1025e2da878f1bce3ad2049c6431ac22544374407b8d2e0184046407980224e8400240618d22191403040778d2e1a443c786f90b6a1a443c786f908e60f4a028c0511a0101ce4a0890b1406085c4f4405380a640f4321878f00cf1c3c0c34053811e08a47b8819080a3179c3988c230cf61a9c44b40479946322c2f386a70a6d01066518c8b01b231fa00ec0b701721b22008c0770f1e3e0c34880790df202fc03980770e2e1e3c3b985eb008e18cc047801b0d2227441e7860f009a182c03c8fb100820144029801d00323e0c07580670022175c2b5819c80f317ac348860f0c1643c40a1406785ee019c705404780ee1d9c03c804700f61a4415d407b80f201dc38b807b00ea037c3c787c31d4609fa03cc0770e2e01ec321807901070234047833280f301ec32180770f1e1dcc03985eb0d2201e47fb85710b8a023c72583cf13a20e8404181b304d5020e1f38c7f06f230a2020ca13008206ca03cc78f189a01ec32180770e2e1e3c3b985eb13f21d9c348856b0ae2020c03c83370bea363c6158097062e)))) (q (q (ReplayFast.packedGroup 6 0x1340048727077a01cc4ab82e1011227f2006c681001a016c66b864700d20262006c0090cde12b4055805b009a1c9c1c388a9001a191c57c83cf0d421b4417780a0801b1a54023400980b60134004808b00f227a45ac8af91a3e009c341806f19ae1c9c1af825d10b60f3c31d8e6d001a04ec1dd83c90c4621ec74240798116002400a807904ca028a03cc08b02a202ac02680ad16662b3c04c872704ba01e464240ad81160de41be826516f502ae2b2856914e9022e046808b0152015a045c08d1ee200240518009011a0c24026808501522ccc1488a5b0116095c45383db1af102a67b8803386fa4e02004c05b00420024017cf71011a386a004c05b00422a340138cd70e4e00246868b592086191454b8033005e33ca053cacf014b0df455940a399120df45e840a186ae322a026cd7b01420dbc55f8bf700b630d410d804d021e19f45bd40a19af6296c050805b15190286506821b009a043c51982591511027e0b4816f0b9e36ea048cf71078d012e036804a80cf15cc097404b9d6e136430585ed0da90086010864300d10086025809100ce1e24321869100423d54319880306b633d40c440918c861e2434886f500421bf4004835b0122047476040678f1201b40338f4500db3dc4131864300d9025615a8f370036025415d409d813a31e41bc8c26813b0aac01683ce81333dc42794031847e00c204bcd811f85024e24d890081231e243b2408786863222042ce8315462cca040c73d05e101ee12c805186b600f2026c359021e00f2021c3b70c69009e7f189c90086009c4a0890b1f0627a41518990808704ac13c403b86ea00ea01ac78b0a4a0132019c4eb119900c639e889480170adc04040078bf61d2c02d81d9001600d42ba868500f636a40188dff07760f94003856109fa00cc3394007805a076403d803500b636a40188dff0d0a0eec003804300a2323c1bb8bd680a31d2c01681d900f600d402d857500a204ba03dc685004a00b402d80350016021459a8b0d16821cbc1df86a5000e23045ad87a7018a2d7c36b82ef00f5021601a800b0e52016c2fd81070ac21a142ba83bf09fa1a94019c8bb118619842a78451039202241008e968063125c2498495006202440194051818a1e52005c08500a2002c01680871ca901460ec809300b5002e0168051010a076402d8025166226a411d8c750016318a042c05b010a0764049c0970126016a04bcda90475021e3968288810b0ff4317802d06d613cc005804280a3016c9058035805a02140288034810b00b400585c0804b00943ae8084804b00943db8084804b021c02d8085053617ec0ec80971c22124c2ba81310dc2024c6e4819513ca1e9490581711baa048401289870209025e043805b010a1a1c04b836d1051025e3948687053617ec0988093157a0c44083824b09d23832049c1310a3a0c42043c3790e521a1c1b889070ac2010a042c02d010a0dc42fd836d0e521a72042c72907fa1a1c48340838d4204f2040c085010e02dc05c8daa806300c434785f9051e0b1c234828480bf3de4382805e80ff13ac8a4407d821e18e47a5407b9cd62a9203cc35b106501de6a5836306d1008e6b2802280eb1c943c040738aca3b82035c6850aca0f0c0cb832680b30bbc02c405189e64c0c45d82550ba60e5a027c051009d014e27580ac80a3014c581821b00a1014e0288073260622ec42c806b15da014c57d8dbd02161aa410c4073957200b41be8ad480d701ac0168ad480d70df446d8ab880c318a4200405f8aca0432012c025013101762e982cc80b31a0436b4053927a014648f8ad480331e2c0dd8018809f067c55c40199a96149467c8dd90baa0a5c20987c30ada00640fe814a809b0d6c81c404b869e094a021c04317f2012c0168c3e8097010c5fc810f18720d64560821b16fa011633c8044808f3adc26c84b5023d010e7b88974808318e47a3403986b6332a015c12b0b99008e3c4863d0d161acc3168f9f0de900863488e34803b02342e040178d42388a009c05f162900468248d431c5d0026348817b011e010c01186370c86005c00883cf1d5a3ec40048a9d14e22a04546802b077a0d0444e85350071002601186431f62010c7568637079e0044010801d002e004c02986910f1e01040238d1d198e33a41f383bd0e4e3404026804f0096036c5c28141001213a41fc84e5129e37c2025c011002e008c3218fb10c6e010c1e78041008e013c0268ce90e4e331c1de8d1d091a3ab40258920809f02342bf404d8046190c0088043002e18dc1e78041008e2fb40298e3906fa0174651404b8046190c00880170c6e010c1e78041008e008466383e71a023ec400980530216143c2ec84a71c9a41946a640478cf6011c66b8ae7073a2eea023c67b1d5a011c1cf83bd085a2b7404e8baa808f19ec023830f17a6045c1be808d0d85011e33d86a70bce10b41a08221008e22740d48d488083008c32186370042010c00b8013002202340204047885a05046b5834080830f3c0208cc707ce05146804041879e179c3538047028a0102023c373079e011c0a285fe808f19ec623846f06f21cd41a040398cf63a42010c0230026004401084532572011c36e883722e9008601186430c6e023c1e78043003a005c00980530022013436f86dd0096176401c807f0b7212140278c7100a2387423b802103e2) (q (ReplayFast.packedGroup 6 0x15201fc04900be015c0278689006e00fc32c808c809301b402e804906f201da02ec0f700b901b6342867b0022003403684b4807f0de401f407986ae0012024c681009101de340803280eb0ffc048407389e20242037c4f70121000e2b5800280cf008403e400b8d1e002a02cc55f04810136033805921b60132023c87100d500ee02283830061003e00d83830049003601d800d06f2011a002c005001d0046002801080270014009406b800a0f3a034c0050609019e002855a80bf0014328405d800a160a02dc00501350166002858c80af00145b34055800a0642027c0051c7101360028e02809700145e34049800a3292023c005194501160028bba8083001457e403f800a2cfa01dc005189d00de0028b2a806700146284031800a3082017c005162900b60028bee804f00145294025800a2b22011c00515dd006e0028aba802f001451e4015800a2b9a006c0051b2a0d92002c02d011e001400a8b94800f17c411f82690d7a43ea002c05b000a437c0034005800e17ec0068005123a016a006c7b7000f005401684f3002a016c00681d9000e4c0c0918067043e3f14044856507861a1445d866108a10036016801b001a005c012400d801a008c98182551175008e00d8023002e2cd2011c379003617ec59485f7162e080c394842a8037016c2e981d906a6001a00bc05b002a17ec002874b0ae6148c10f812300ba0c240ed81d501ae05dc83480171ada006c325826d03550036006802326060c5c45d85d300d612fa011c0231609003600690e3128d008e19585fb000a1cbc195802d00b6001c35288bb10b2221c8718e890e3e0c6c2798dc71f9a017c81b84e90ac6042c0c4898d1ada3f7c84940178b16219c3a985d8802b174c02d4011802a00445f1401591a6365464d401187063112007c32b008a0f3a006cf71011e0016002800700b600345b08091000a02344fd8098801b0244002808d0006003404c84fb118e03d2006c005000e0b3c02d4005811a2e52001c003015200349404003811a3dc400180050a2240d40549280800b000c0028eb10152148481a8c850f16485c567807b171d001605480030b3200146398c810b0200ac1ad852700fe0262002c01500070014001800f011e30b2002c379002200341c18b8e8007005c0078011001a000c3458767000a23540034017801e005c008800d0005005e007808f001a00440518011002e003494082ef0149005e007800d00461ca433f8d6f0d2e009c00b8033000a00340078729002232142f88f5b047e272c31a8c731f9e0a242794027801e001c39486a51176221c0088005004e3a3c5678b331aea3aac1dd83c3012202640988d56804f003c39486a511760df45858ab306e2092c1564023801a2f2c0208011805a003e0028c350706174c5e9400d8ba60012004c3c1012100160178011002a0044015804d000a008c0138011005e00c47588009001e0ff401b872506fa2ccc7478081001a181201bcab316162e3c5e482e51bc208141c9400f801e2f2a018c0270012011c0188023000a00dc01f8c8500aa00ec599403f806e00c40138023000a0df45858bcd175e00ea01bc027014d00c60158010804f40ec008402394b60df47b88a32800b0044004800515e63dc45e5800f00f6343a007c10f00810016008903b001e04240028023009a009c01b8033006100de33f8725048e2bd2018c023000a003c0138109009a0e142178011005e00545c7904b1909009e0138010801f00140118011005e14843c59035242e00c42b8812f014600fc004837b002200bc290878b242e40d4026803700ae003a01fc011005e14843c59217206a029a01bc00906f6004401785210f16485c0268125001d00c6008802f0a421e2c90b90350046013401984f3049a3212007d0350e4a0e142178031001e3212018c2ef18650016008802f0c9200141ad8616800b00443c4800500623132002c011005e0014018c02b0aed00163498649109e001411b8e1f11f5008e008802f0e7a1904758803111261a4c0118577109e001435c92b8806300440178eb1021200440178eb10c821c940268685070e22a40188037141a013c57883d909d200fc05240378e4a01343428387115200bc008803100b20044017864106fa0d545e84031821e32247ea8909190e1a5c7ad85f1207600c2008c00900b6013468980371916004454b86850eba0122008c05b0096156c008404b80b600243428d128023016c01b8c8b01ca016c01b8c8b0012344c017804d009601a4349847504620c0442a863f002216a404a4011846218fc1e7847510aa1a5c57c89e9023634cc66b834b078600445e940699a3e01d445486d10d3634741138049986a335c1e1838300920d2c5e9404b80b600246898af916b2092c3928605151900de02d8379186900be02d802f01220024026802b06b6012c274806909da13dc037803719da06ec682406f95d206ec578403786b63dc40378071006e02740288259177901be04883c106b601dc1fe8d0b0cfe0122034c02b011a0262025c02b011a02640468f710096296c1be8a328097159c048804b009a1a140ab404b811a3dc40048047979601061be8c82801b02140434009801210fc0048db90d2a016c00680410096347a020cf71001a00240108041004f013c68b807b17a10036055800d01223dc4046868109e6) (ReplayFast.packedGroup 4 0xac2005cf710039000e00280df016602bc0058987106a000c00c400b800a002c06f802b1ee202342ec85c11ee20234279806f2281002e0578169064621240468f71013e110a003c35b000b01243ae80491b2a001c008800500163cac006802f002e006c009822c801b0e0c006400b801601ac0e2804880170014350800d000a002c003800f070600bc022836d0e4e0982007c00d0706006a006c005001e003434d80310e4e002c003803f002a22a41c3801100b500560038037000a0094173803f0da5003e007801196a60122007c0310e4e002c024808d000e0014013805b004a00dc0f6825d0022013c035400b809a012449d83fc800f001c02a800e800f01246ca803300760014024801f00464bfc01690290e261a5c34d800d00161a3c0038015008606b2016c8a9000a00fc367402380920c2c00883c307fa00fc49384b0803f0124035801f002201e400280830089007e07b8048802b1a5c3508046800b01240168791007e015c019805f0652042c0028015008219c402c8022800b012404683b51b2a007c19089dd00220c4c02f8eb300ba00fc0358005008a012c01780690479017e024808d0a26263c97f8065029a205a02ec63f0c61015e1ab804880ab36540244033927a0122016c04900660e0c6ca802c809f1a3480140499ee2))) (q (q (ReplayFast.packedGroup 3 0x1c4007800708fa44aa009c00f07a90046002800f0c2600443268789204e00140078b95046a001c01585630e6e170403986130232177c1fe84f30012122c255885d087610f4220860100ea09cc7d24011800a003c18181192275003e0028b95046a003c3208649031200442b1803d04b2215c00985790126025a009c8dd04722e62008c005172a003c32081890bbe001c2e0802b00a613ca007c0051c8e158c00385c10056149c279800d89d6452a005c2e705ca093a003c0350009000e003800301c603fa001c005007203fc002802b0006145400280af005206ec39f80df0b9e02347b88315029e002c279844300de) (ReplayFast.packedGroup 2 0x1bc0058679000a00046e582750a2a0464880400d800a0084256864710660c2433c8eec8007001401584f30012001c2e0800320fa191c293800d0ac5002e004800b095a003a005c0050012008411a8309192a002c778400f800a0024010800708fa3c02004c00500562e5400784f30012004c00280110312)) (q (ReplayFast.packedGroup 1 0x439e829900ce18e42f487791dda01843154001800a000c0058009004208d40c48001130a018c0284001800a001c2e0802b09e608d40048003001a) (ReplayFast.packedGroup 0 0xa0d6c00282ab1ee2001411a80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41248 : (runProg 6 (evenMask 217) (s41248,get4 s41248 0) p41248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41248 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7254 u28 28),(R u1 Z5 1)⟩,⟨Z758,Z4713,Z758,Z758⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5518 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2584 u52 52),(R Z6372 u82 82),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3762,(R (R Z7517 u40 40) u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z5019,Z1028,Z1028⟩,⟨(R Z2079 u102 102),Z5625,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6708,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4086,(R (R Z7690 u28 28) u99 99),(R u65 Z424 65)⟩,⟨Z1223,(R Z5188 u84 84),Z1223,Z1223⟩,⟨(R Z2266 u12 12),Z5812,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R Z4390 u93 93),(R Z7831 u99 99),Z599⟩,⟨(R u31 Z1564 31),(R Z5426 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u63 Z2407 63),Z6080,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7009 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7306,(R u65 Z25 65)⟩,⟨Z799,Z4932,Z799,Z799⟩,⟨Z1870,(R Z5549 u93 93),Z1870,Z1870⟩,⟨(R Z2635 u52 52),Z6440,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R (R (R Z7559 u40 40) u52 52) u82 82),(R u7 Z305 7)⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5647,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2830 63),(R Z6738 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4174 u84 84),Z7727,(R u76 Z477 76)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5228 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2285,Z5839,Z2285,Z2285⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6869 u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z652,Z4430,Z652,Z652⟩,⟨(R (R Z1656 u94 94) u95 95),Z5446,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2452 u127 127),Z6160,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3324,(R Z7058 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R Z7413 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4967 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u102 102),(R Z5573 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z6516 u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R Z7591 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5108 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),Z5691,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2873 u127 127),Z6761,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z525 76),Z4248,(R (R Z7759 u28 28) u40 40),(R u76 Z525 76)⟩,⟨(R Z1389 u95 95),Z5251,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,Z5930,Z2330,Z2330⟩,⟨(R u121 Z3048 121),Z6901,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,Z4486,Z679,Z679⟩,⟨Z1726,Z5475,Z1726,Z1726⟩,⟨Z2490,(R Z6240 u82 82),Z2490,Z2490⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R (R Z7469 u40 40) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z4986,Z941,Z941⟩,⟨(R u71 Z2007 71),Z5596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2738,(R Z6644 u99 99),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),Z3884,(R (R Z7625 u40 40) u52 52),(R u71 Z366 71)⟩,⟨Z1182,(R Z5150 u84 84),Z1182,Z1182⟩,⟨Z2238,Z5772,Z2238,Z2238⟩,⟨Z2913,Z6810,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z583 76),Z4350,(R (R Z7810 u40 40) u52 52),(R u76 Z583 76)⟩,⟨(R u31 Z1450 31),Z5296,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6012 u40 40),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R Z3120 u122 122),Z6942,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,Z5496,Z1767,Z1767⟩,⟨(R u57 Z2512 57),Z6304,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R (R Z7273 u40 40) u99 99),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),(R Z4908 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1858,(R Z5524 u93 93),Z1858,Z1858⟩,⟨(R Z2607 u122 122),(R Z6392 u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z247,Z3778,(R (R (R Z7524 u28 28) u82 82) u99 99),Z247⟩,⟨Z1047,Z5031,Z1047,Z1047⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6716,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R (R Z7695 u28 28) u52 52),(R u65 Z431 65)⟩,⟨(R Z1230 u84 84),Z5212,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2272 76),Z5819,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4397 u93 93),(R Z7843 u40 40),Z620⟩,⟨(R u31 Z1574 31),Z5431,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2423,Z6100,Z2423,Z2423⟩,⟨(R u126 Z3301 126),(R Z7018 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7337,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R Z4952 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1876 38),(R Z5557 u93 93),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2646,(R Z6456 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z3827,Z7567,(R u7 Z317 7)⟩,⟨Z1089,(R Z5070 u84 84),Z1089,Z1089⟩,⟨Z2151,Z5664,Z2151,Z2151⟩,⟨Z2837,Z6744,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z481 76),(R Z4183 u84 84),(R (R Z7741 u28 28) u99 99),(R u76 Z481 76)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5232 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2289,Z5857,Z2289,Z2289⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6877 u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z657,Z4436,Z657,Z657⟩,⟨(R u1 Z1666 1),Z5451,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6180 u82 82),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3337,(R Z7068 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7434 u28 28),(R u65 Z62 65)⟩,⟨(R Z859 u82 82),(R Z4972 u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u38 Z1943 38),(R Z5578 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2709,Z6532,Z2709,Z2709⟩⟩,⟨⟨Z334,Z3868,(R (R Z7595 u28 28) u52 52),Z334⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5113 u84 84) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2194,Z5753,Z2194,Z2194⟩,⟨(R Z2877 u127 127),(R Z6774 u40 40),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z535,Z4319,(R Z7763 u28 28),Z535⟩,⟨(R Z1393 u95 95),Z5270,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,Z5956,Z2339,Z2339⟩,⟨(R Z3069 u127 127),(R Z6918 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z687,Z4554,Z687,Z687⟩,⟨Z1741,Z5481,Z1741,Z1741⟩,⟨Z2497,(R Z6256 u28 28),Z2497,Z2497⟩,⟨Z3388,(R (R Z7130 u28 28) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R Z7479 u40 40),Z160⟩,⟨(R Z964 u84 84),Z4992,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z5611,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,Z6660,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z3914,(R Z7630 u52 52),(R u71 Z370 71)⟩,⟨Z1196,(R Z5157 u84 84),Z1196,Z1196⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,⟨Z2920,(R Z6816 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u76 Z587 76),Z4362,(R (R Z7818 u40 40) u99 99),(R u76 Z587 76)⟩,⟨(R Z1472 u61 61),Z5303,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6028,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6963,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4644,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨(R u121 Z2535 121),(R Z6324 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R (R Z7205 u28 28) u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R (R Z7285 u40 40) u52 52),(R u1 Z17 1)⟩,⟨Z787,(R Z4918 u84 84),Z787,Z787⟩,⟨Z1862,(R Z5529 u93 93),Z1862,Z1862⟩,⟨(R (R Z2612 u82 82) u122 122),Z6408,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨Z290,Z3787,(R (R Z7530 u28 28) u82 82),Z290⟩,⟨(R Z1070 u93 93),Z5037,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2112 121),Z5634,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2809 126),(R Z6726 u40 40),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4133 u84 84) u93 93),Z7708,(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),Z5218,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2276,Z5824,Z2276,Z2276⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z626,(R Z4408 u93 93),Z626,Z626⟩,⟨(R u31 Z1614 31),Z5436,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2432,(R Z6116 u82 82),Z2432,Z2432⟩,⟨(R u126 Z3305 126),Z7031,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R (R Z7360 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4957,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5562 u93 93),Z1888,Z1888⟩,⟨(R Z2663 u99 99),Z6480,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R Z7581 u99 99),(R u71 Z321 71)⟩,⟨Z1118,(R Z5093 u84 84),Z1118,Z1118⟩,⟨Z2162,Z5669,Z2162,Z2162⟩,⟨Z2848,Z6748,Z2848,Z2848⟩⟩,⟨⟨(R u90 Z485 90),(R Z4200 u93 93),(R (R Z7746 u28 28) u52 52),(R u90 Z485 90)⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨Z2306,Z5866,Z2306,Z2306⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6881 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z663,Z4450,Z663,Z663⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6208 u99 99),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3355,(R Z7077 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7445 u28 28),(R u65 Z68 65)⟩,⟨Z887,(R Z4976 u93 93),Z887,Z887⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5584 u93 93),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2718 u84 84),(R Z6568 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z3876,Z7609,(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5120 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2204,Z5758,Z2204,Z2204⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6788 u40 40),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4330,(R Z7767 u28 28),(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),Z5279,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2346,Z5972,Z2346,Z2346⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6925 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z696,Z4570,Z696,Z696⟩,⟨Z1754,Z5485,Z1754,Z1754⟩,⟨Z2501,(R Z6276 u40 40),Z2501,Z2501⟩,⟨Z3415,(R Z7147 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R (R Z7494 u82 82) u99 99),(R Z166 u12 12)⟩,⟨Z971,Z5000,Z971,Z971⟩,⟨Z2062,Z5615,Z2062,Z2062⟩,⟨Z2770,(R Z6676 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z392 1),Z3955,(R Z7641 u52 52),(R u1 Z392 1)⟩,⟨Z1203,(R Z5165 u84 84),Z1203,Z1203⟩,⟨Z2247,Z5793,Z2247,Z2247⟩,⟨Z2924,(R Z6829 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u76 Z591 76),(R Z4371 u93 93),(R Z7822 u99 99),(R u76 Z591 76)⟩,⟨(R u62 Z1515 62),Z5310,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z6044,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6980 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4660,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1791,(R Z5509 u93 93),Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z6340,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,(R Z7220 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7294,(R u65 Z21 65)⟩,⟨Z794,Z4924,Z794,Z794⟩,⟨(R Z1866 u99 99),(R Z5544 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2631,(R Z6424 u99 99),Z2631,Z2631⟩⟩,⟨⟨(R Z297 u102 102),Z3805,(R (R (R Z7547 u40 40) u82 82) u99 99),(R Z297 u102 102)⟩,⟨(R Z1075 u93 93),Z5043,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2121 121),Z5640,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2826,Z6732,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),(R Z4154 u84 84),(R Z7715 u99 99),(R u76 Z470 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5223 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2281 76),Z5830,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z2960 121),(R Z6865 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z647,Z4421,Z647,Z647⟩,⟨Z1652,Z5440,Z1652,Z1652⟩,⟨(R Z2448 u127 127),Z6140,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3318,Z7045,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7384,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4961,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1914,(R Z5567 u93 93),Z1914,Z1914⟩,⟨Z2694,(R Z6496 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R Z7586 u52 52),(R u71 Z326 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5099 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2177,Z5676,Z2177,Z2177⟩,⟨Z2857,(R Z6757 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R Z515 u12 12),Z4206,(R (R Z7751 u28 28) u99 99),(R Z515 u12 12)⟩,⟨Z1375,Z5242,Z1375,Z1375⟩,⟨(R Z2318 u61 61),Z5894,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z669,Z4464,Z669,Z669⟩,⟨(R Z1706 u99 99),Z5470,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2486,Z6224,Z2486,Z2486⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7452 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R u7 Z1993 7),Z5591,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2729,Z6628,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z362 71),Z3880,(R Z7615 u99 99),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5128 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z5768,Z2213,Z2213⟩,⟨Z2905,(R (R Z6801 u40 40) u82 82),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z579 76),Z4340,(R (R Z7801 u52 52) u99 99),(R u76 Z579 76)⟩,⟨(R u90 Z1433 90),Z5290,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2354 62),Z5988,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3115,Z6933,Z3115,Z3115⟩⟩,⟨⟨(R Z703 u94 94),Z4594,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1761 u102 102),Z5490,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2505,(R Z6288 u52 52),Z2505,Z2505⟩,⟨Z3425,(R (R Z7153 u40 40) u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,(R (R Z7510 u52 52) u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5015,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2075,Z5620,Z2075,Z2075⟩,⟨(R u62 Z2777 62),Z6692,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4072,(R Z7667 u99 99),(R u65 Z415 65)⟩,⟨Z1210,(R Z5170 u84 84),Z1210,Z1210⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨Z2928,Z6835,Z2928,Z2928⟩⟩,⟨⟨(R u76 Z595 76),(R Z4382 u93 93),(R (R Z7826 u40 40) u99 99),(R u76 Z595 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5422 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2401,Z6057,Z2401,Z2401⟩,⟨(R u126 Z3201 126),(R Z6990 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z5514 u93 93),Z1827,Z1827⟩,⟨(R u121 Z2551 121),(R Z6352 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3495,Z7247,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7267 u40 40),(R u1 Z6 1)⟩,⟨Z772,Z4716,Z772,Z772⟩,⟨Z1855,(R Z5519 u93 93),Z1855,Z1855⟩,⟨(R Z2586 u52 52),(R (R Z6376 u82 82) u99 99),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3763,(R Z7518 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5022,Z1032,Z1032⟩,⟨(R Z2080 u102 102),Z5626,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 Z2787 62),(R Z6712 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4094,(R (R Z7692 u28 28) u40 40),(R u65 Z427 65)⟩,⟨Z1224,(R Z5190 u84 84),Z1224,Z1224⟩,⟨(R Z2267 u12 12),Z5814,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z2940 57),(R Z6844 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z606,(R Z4392 u93 93),(R (R Z7832 u52 52) u99 99),Z606⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5427 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2408,(R Z6084 u40 40),Z2408,Z2408⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7011 u40 40),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7313 u82 82) u99 99),(R u65 Z26 65)⟩,⟨Z800,Z4933,Z800,Z800⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨(R Z2637 u52 52),(R Z6444 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3820,(R Z7561 u82 82),(R u7 Z306 7)⟩,⟨Z1084,(R Z5065 u84 84),Z1084,Z1084⟩,⟨Z2131,Z5648,Z2131,Z2131⟩,⟨Z2832,Z6740,Z2832,Z2832⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4176 u84 84),(R Z7728 u52 52),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5229 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2286 76),Z5841,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6874 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,Z4431,Z653,Z653⟩,⟨(R Z1658 u94 94),Z5447,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2453 u127 127),Z6168,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3325,(R Z7061 u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7415,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4969 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R Z5574 u93 93),Z1923,Z1923⟩,⟨Z2703,Z6520,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R (R Z7592 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5109 u84 84) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2187 u122 122),Z5695,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2874,(R Z6762 u52 52),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z526 76),(R Z4314 u93 93),(R (R Z7760 u28 28) u40 40),(R u76 Z526 76)⟩,⟨(R Z1390 u95 95),Z5252,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2332,(R Z5934 u40 40),Z2332,Z2332⟩,⟨(R u121 Z3058 121),(R Z6907 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z680,Z4490,Z680,Z680⟩,⟨(R u38 Z1729 38),Z5476,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2491,Z6244,Z2491,Z2491⟩,⟨Z3384,(R Z7118 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R Z7471 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4987,Z942,Z942⟩,⟨(R u71 Z2012 71),Z5608,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2740 u61 61),(R (R Z6648 u52 52) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z3885,(R Z7626 u40 40),(R u71 Z367 71)⟩,⟨Z1187,(R Z5151 u84 84),Z1187,Z1187⟩,⟨(R Z2239 u99 99),Z5775,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2914,(R Z6811 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z584 76),Z4352,Z7812,(R u76 Z584 76)⟩,⟨(R u31 Z1458 31),Z5299,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2364 62),Z6016,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3121 u122 122),(R (R Z6954 u40 40) u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4624,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1768,Z5497,Z1768,Z1768⟩,⟨(R u57 Z2515 57),Z6308,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3443,(R Z7168 u52 52),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R Z7275 u99 99),(R u1 Z14 1)⟩,⟨Z782,(R Z4911 u84 84),Z782,Z782⟩,⟨Z1859,(R Z5525 u93 93),Z1859,Z1859⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z6396 u52 52) u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R u38 Z267 38),Z3780,(R (R (R Z7526 u28 28) u40 40) u82 82),(R u38 Z267 38)⟩,⟨Z1049,Z5032,Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5630,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2800 126),(R Z6721 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z440,Z4116,(R Z7696 u28 28),Z440⟩,⟨(R Z1231 u84 84),Z5214,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2273,Z5820,Z2273,Z2273⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6856 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z621,(R Z4400 u93 93),(R (R Z7844 u40 40) u52 52),Z621⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨Z2428,Z6104,Z2428,Z2428⟩,⟨(R u126 Z3302 126),(R (R Z7020 u52 52) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,(R Z7346 u99 99),(R u65 Z30 65)⟩,⟨Z804,Z4953,Z804,Z804⟩,⟨(R u38 Z1877 38),(R Z5559 u93 93),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R Z2660 u99 99),(R Z6468 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),Z3828,(R Z7568 u28 28),(R u71 Z318 71)⟩,⟨Z1090,(R Z5071 u84 84),Z1090,Z1090⟩,⟨Z2157,Z5665,Z2157,Z2157⟩,⟨Z2838,Z6745,Z2838,Z2838⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4184 u84 84),(R (R Z7743 u28 28) u40 40),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z658,Z4440,Z658,Z658⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),Z6184,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z7436,(R u65 Z63 65)⟩,⟨Z877,(R Z4973 u93 93),Z877,Z877⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5579 u93 93),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2714 u84 84),(R Z6548 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R Z7596 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5117 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z5754,Z2196,Z2196⟩,⟨Z2878,Z6775,Z2878,Z2878⟩⟩,⟨⟨Z545,Z4320,(R (R Z7764 u28 28) u52 52),Z545⟩,⟨(R u90 Z1421 90),Z5271,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z689,Z4558,Z689,Z689⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨Z2498,Z6264,Z2498,Z2498⟩,⟨Z3390,(R (R Z7132 u28 28) u40 40),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z7484 u52 52),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),Z4994,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z5612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2766,Z6664,Z2766,Z2766⟩⟩,⟨⟨Z386,(R Z3918 u93 93),(R Z7632 u52 52),Z386⟩,⟨Z1197,(R Z5158 u84 84),Z1197,Z1197⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨Z2921,(R Z6822 u99 99),Z2921,Z2921⟩⟩,⟨⟨(R u76 Z588 76),Z4364,(R Z7819 u99 99),(R u76 Z588 76)⟩,⟨(R u62 Z1504 62),Z5305,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3191 62),(R Z6966 u40 40),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5503,Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z6328,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,(R (R Z7208 u82 82) u99 99),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7288 u52 52),(R u1 Z18 1)⟩,⟨Z788,(R Z4919 u84 84),Z788,Z788⟩,⟨Z1863,(R Z5530 u93 93),Z1863,Z1863⟩,⟨Z2613,(R Z6409 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z294,Z3789,(R (R Z7541 u40 40) u82 82),Z294⟩,⟨Z1072,Z5038,Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z5635,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),Z6727,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4136 u84 84) u93 93),(R Z7712 u99 99),(R Z462 u12 12)⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R u76 Z2277 76),Z5826,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2957 121),(R Z6861 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,(R Z4412 u93 93),Z629,Z629⟩,⟨(R (R Z1632 u28 28) u64 64),Z5437,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2434,Z6120,Z2434,Z2434⟩,⟨(R u126 Z3306 126),(R Z7032 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7361 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5563 u93 93),Z1897,Z1897⟩,⟨(R Z2664 u99 99),Z6484,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z3835,Z7582,(R u71 Z322 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5094 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z486 90),Z4201,(R Z7747 u28 28),(R u90 Z486 90)⟩,⟨(R u31 Z1358 31),Z5239,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6883 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z664,Z4453,Z664,Z664⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2481,Z6212,Z2481,Z2481⟩,⟨Z3357,Z7078,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R Z7446 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R Z888 u26 26),(R Z4977 u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨Z2719,Z6608,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R Z7612 u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5123 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5759,Z2207,Z2207⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z6791 u52 52),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4332,(R (R Z7768 u28 28) u52 52),(R u76 Z576 76)⟩,⟨Z1427,Z5285,Z1427,Z1427⟩,⟨Z2347,(R Z5976 u82 82),Z2347,Z2347⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6928,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4576,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1758,Z5486,Z1758,Z1758⟩,⟨Z2502,Z6280,Z2502,Z2502⟩,⟨Z3418,Z7148,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3752,(R (R Z7496 u40 40) u82 82),(R u76 Z182 76)⟩,⟨Z973,Z5012,Z973,Z973⟩,⟨Z2064,Z5617,Z2064,Z2064⟩,⟨Z2771,(R Z6680 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z398 1),(R Z4050 u84 84),(R Z7644 u28 28),(R u1 Z398 1)⟩,⟨Z1205,(R Z5166 u84 84),Z1205,Z1205⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,⟨Z2925,Z6831,Z2925,Z2925⟩⟩,⟨⟨(R u76 Z592 76),(R Z4372 u93 93),(R (R Z7823 u40 40) u99 99),(R u76 Z592 76)⟩,⟨(R u62 Z1516 62),(R Z5418 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),(R Z6048 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3195 126),(R Z6982 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4662,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z5511 u93 93),Z1818,Z1818⟩,⟨(R u121 Z2547 121),(R Z6344 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,(R Z7222 u40 40),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7297 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z4925,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1867 u99 99),(R Z5545 u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2632,Z6428,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u102 102),Z3806,(R (R Z7549 u82 82) u99 99),(R Z298 u102 102)⟩,⟨Z1076,Z5044,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z5641,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2827 63),Z6733,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4158 u84 84),(R (R Z7716 u52 52) u99 99),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5225 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2282,Z5832,Z2282,Z2282⟩,⟨(R u121 Z2961 121),(R Z6866 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4422,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5441,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2449,(R Z6144 u99 99),Z2449,Z2449⟩,⟨Z3319,(R Z7048 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7388 u40 40),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),Z4962,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u102 102),(R Z5568 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2695,(R Z6508 u99 99),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z327 71),Z3859,Z7587,(R u71 Z327 71)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5100 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2180,Z5678,Z2180,Z2180⟩,⟨Z2863,Z6758,Z2863,Z2863⟩⟩,⟨⟨(R Z518 u12 12),Z4226,(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z518 u12 12)⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨(R Z2319 u61 61),(R Z5898 u82 82),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z675,Z4474,Z675,Z675⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨Z2487,(R Z6228 u52 52),Z2487,Z2487⟩,⟨Z3375,(R Z7100 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z7463 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z930,Z4983,Z930,Z930⟩,⟨(R u7 Z1995 7),Z5592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2731,(R Z6632 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),Z3881,(R (R Z7616 u52 52) u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2222,Z5769,Z2222,Z2222⟩,⟨Z2909,(R Z6802 u82 82),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z580 76),Z4342,(R Z7803 u40 40),(R u76 Z580 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5293,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5992 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3117,(R Z6936 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z704 u94 94),Z4602,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1762,Z5491,Z1762,Z1762⟩,⟨Z2506,Z6292,Z2506,Z2506⟩,⟨Z3427,(R Z7155 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3758,(R Z7511 u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨Z2076,Z5621,Z2076,Z2076⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6696 u52 52),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4074,(R Z7672 u99 99),(R u65 Z418 65)⟩,⟨Z1212,(R Z5175 u84 84),Z1212,Z1212⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨Z2929,(R Z6837 u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u76 Z596 76),(R Z4384 u93 93),(R Z7827 u99 99),(R u76 Z596 76)⟩,⟨(R u31 Z1558 31),(R Z5423 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2402,Z6060,Z2402,Z2402⟩,⟨(R u126 Z3202 126),(R (R Z6996 u28 28) u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4696,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z5515 u93 93),Z1833,Z1833⟩,⟨Z2560,(R Z6356 u82 82),Z2560,Z2560⟩,⟨Z3498,(R Z7249 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,Z7268,(R u1 Z7 1)⟩,⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨Z1856,(R Z5522 u93 93),Z1856,Z1856⟩,⟨Z2589,(R Z6380 u82 82),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3775,(R (R Z7520 u52 52) u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5027,Z1044,Z1044⟩,⟨Z2081,Z5627,Z2081,Z2081⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6713,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4096,(R Z7693 u28 28),(R u65 Z428 65)⟩,⟨Z1228,(R Z5208 u93 93),Z1228,Z1228⟩,⟨Z2269,Z5817,Z2269,Z2269⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,(R Z4394 u93 93),(R Z7834 u40 40),Z609⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5428 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u63 Z2413 63),Z6092,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7014 u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7322 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z4934,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1873 38),(R Z5552 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2643,Z6448,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R Z7563 u82 82),(R u7 Z314 7)⟩,⟨Z1086,(R Z5066 u84 84),Z1086,Z1086⟩,⟨Z2136,Z5650,Z2136,Z2136⟩,⟨(R u63 Z2833 63),(R Z6741 u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4178 u84 84),Z7729,(R u76 Z479 76)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5230 u93 93),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u76 Z2287 76),Z5848,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6875 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,Z4432,Z654,Z654⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z7416 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4970 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1931 38),(R Z5575 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2704,Z6524,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5111 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u122 122),Z5700,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2875 u127 127),Z6764,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4316 u93 93),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u76 Z529 76)⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨Z2334,Z5942,Z2334,Z2334⟩,⟨(R u121 Z3059 121),(R Z6910 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z682,Z4494,Z682,Z682⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨Z2493,Z6248,Z2493,Z2493⟩,⟨Z3385,Z7120,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3727,(R (R Z7472 u52 52) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4988,Z943,Z943⟩,⟨(R u71 Z2013 71),Z5609,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2741 u61 61),(R Z6652 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z3899,Z7627,(R u71 Z368 71)⟩,⟨Z1193,(R Z5154 u84 84),Z1193,Z1193⟩,⟨(R Z2240 u99 99),Z5777,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2916,(R Z6813 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z585 76),Z4356,(R Z7813 u52 52),(R u76 Z585 76)⟩,⟨(R u31 Z1459 31),Z5300,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6020,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3123 u122 122),(R (R Z6957 u52 52) u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4630,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u57 Z2516 57),(R Z6312 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3445,(R Z7195 u99 99),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R (R Z7276 u52 52) u99 99),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),(R Z4913 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1860,(R Z5526 u93 93),Z1860,Z1860⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6400 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z268,Z3782,(R (R Z7528 u28 28) u82 82),Z268⟩,⟨Z1053,Z5034,Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z5632,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2803 126),(R Z6724 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z447,(R Z4130 u84 84),(R Z7705 u99 99),Z447⟩,⟨Z1232,Z5215,Z1232,Z1232⟩,⟨Z2274,Z5821,Z2274,Z2274⟩,⟨(R u121 Z2954 121),(R Z6858 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z623,(R Z4404 u93 93),(R Z7845 u40 40),Z623⟩,⟨(R u31 Z1608 31),Z5434,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2429,Z6108,Z2429,Z2429⟩,⟨(R u126 Z3303 126),(R Z7025 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R (R Z7357 u28 28) u40 40),(R u65 Z31 65)⟩,⟨Z808,Z4954,Z808,Z808⟩,⟨(R u38 Z1879 38),(R Z5560 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2661,Z6472,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z3829,Z7577,(R u71 Z319 71)⟩,⟨Z1102,(R (R Z5088 u84 84) u93 93),Z1102,Z1102⟩,⟨Z2159,Z5666,Z2159,Z2159⟩,⟨(R u63 Z2839 63),(R Z6746 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4196,(R Z7744 u28 28),(R u90 Z483 90)⟩,⟨(R u31 Z1352 31),Z5235,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2297,Z5860,Z2297,Z2297⟩,⟨(R u57 Z3021 57),(R Z6879 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z660,Z4442,Z660,Z660⟩,⟨(R u1 Z1674 1),Z5464,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6188,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3352,(R Z7072 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7437 u99 99),(R u65 Z65 65)⟩,⟨Z880,(R Z4974 u93 93),Z880,Z880⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5581 u93 93),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2715 u84 84),(R (R Z6552 u28 28) u40 40),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R Z7607 u40 40),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5118 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2198,Z5755,Z2198,Z2198⟩,⟨Z2882,(R Z6783 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z573 76),Z4322,(R Z7765 u28 28),(R u76 Z573 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5273,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨(R (R Z3092 u52 52) u64 64),Z6920,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z691,Z4562,Z691,Z691⟩,⟨Z1752,Z5483,Z1752,Z1752⟩,⟨Z2499,(R Z6268 u99 99),Z2499,Z2499⟩,⟨Z3412,(R Z7133 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R Z7490 u82 82),(R Z163 u12 12)⟩,⟨(R Z967 u84 84),Z4995,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u99 99),Z5613,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2767,(R Z6668 u52 52),Z2767,Z2767⟩⟩,⟨⟨Z387,Z3923,(R Z7633 u28 28),Z387⟩,⟨Z1199,(R Z5162 u84 84),Z1199,Z1199⟩,⟨Z2244,Z5790,Z2244,Z2244⟩,⟨Z2922,(R Z6824 u40 40),Z2922,Z2922⟩⟩,⟨⟨(R u76 Z589 76),(R Z4369 u93 93),(R Z7820 u99 99),(R u76 Z589 76)⟩,⟨(R u62 Z1509 62),Z5307,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),Z6036,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u62 Z3192 62),Z6976,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4654,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R u121 Z2541 121),(R Z6332 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,(R (R Z7210 u40 40) u82 82),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7292 u52 52),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z4922,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1864,(R Z5542 u93 93),Z1864,Z1864⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u102 102),Z3801,(R Z7542 u82 82),(R Z295 u102 102)⟩,⟨(R Z1073 u93 93),Z5039,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2117 121),Z5636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2816 126),(R Z6729 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4142 u84 84),(R (R Z7713 u40 40) u99 99),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2278 76),Z5828,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2958 121),(R Z6863 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z632,(R Z4414 u93 93),Z632,Z632⟩,⟨Z1649,Z5438,Z1649,Z1649⟩,⟨Z2438,Z6124,Z2438,Z2438⟩,⟨(R Z3315 u127 127),Z7033,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7372 u40 40),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,(R Z5564 u93 93),Z1909,Z1909⟩,⟨(R Z2665 u99 99),(R Z6488 u52 52),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z324 71),Z3837,(R Z7583 u40 40),(R u71 Z324 71)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5096 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2173,Z5673,Z2173,Z2173⟩,⟨Z2854,(R Z6754 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z493,Z4203,(R (R (R Z7749 u28 28) u40 40) u99 99),Z493⟩,⟨(R u31 Z1360 31),Z5240,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2313,Z5874,Z2313,Z2313⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6887 u82 82),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z666,Z4455,Z666,Z666⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R Z6216 u40 40),Z2482,Z2482⟩,⟨Z3359,(R (R Z7090 u40 40) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3677,(R (R Z7448 u28 28) u40 40),(R Z87 u82 82)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨(R u7 Z1990 7),Z5589,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2722,Z6616,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R (R Z7613 u40 40) u99 99),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5124 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z5761,Z2209,Z2209⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z6796 u28 28) u82 82),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4334,(R (R Z7798 u40 40) u99 99),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),Z5288,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,Z5980,Z2348,Z2348⟩,⟨Z3102,Z6931,Z3102,Z3102⟩⟩,⟨⟨(R Z701 u94 94),Z4582,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1759 u102 102),Z5488,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2503,Z6281,Z2503,Z2503⟩,⟨Z3422,Z7149,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3754,(R Z7497 u82 82),(R Z190 u84 84)⟩,⟨Z976,Z5013,Z976,Z976⟩,⟨Z2073,Z5618,Z2073,Z2073⟩,⟨Z2772,(R (R Z6684 u40 40) u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z404 1),Z4064,(R Z7648 u28 28),(R u1 Z404 1)⟩,⟨Z1206,(R Z5167 u84 84),Z1206,Z1206⟩,⟨Z2250,Z5797,Z2250,Z2250⟩,⟨Z2926,(R Z6832 u99 99),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z593 76),(R Z4374 u93 93),(R (R Z7824 u40 40) u99 99),(R u76 Z593 76)⟩,⟨(R u62 Z1520 62),(R Z5419 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z6052,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3197 126),Z6984,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z5512 u93 93),Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z6345,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3488,(R Z7241 u99 99),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R Z7300 u99 99),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z4927,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1868 u99 99),(R Z5547 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2633,(R Z6432 u40 40),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z303 7),Z3808,(R (R Z7551 u82 82) u99 99),(R u7 Z303 7)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5643,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2828,Z6735,Z2828,Z2828⟩⟩,⟨⟨Z473,(R Z4162 u84 84),(R Z7717 u99 99),Z473⟩,⟨(R u121 Z1276 121),(R Z5226 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),Z5833,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z2962 121),(R (R Z6867 u52 52) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4423,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5444,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2450 u127 127),Z6148,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3321,(R Z7054 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7394,(R u1 Z40 1)⟩,⟨(R u1 Z830 1),Z4964,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1920 u102 102),(R Z5569 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2697,Z6512,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R Z7589 u28 28),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5102 u84 84) u93 93),Z1129,Z1129⟩,⟨(R Z2183 u122 122),Z5685,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2864,(R Z6759 u40 40),Z2864,Z2864⟩⟩,⟨⟨Z519,Z4240,(R (R Z7753 u28 28) u99 99),Z519⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨(R Z2320 u61 61),Z5906,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3046 121),(R Z6894 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z676,Z4478,Z676,Z676⟩,⟨(R u38 Z1723 38),Z5473,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2488,Z6232,Z2488,Z2488⟩,⟨Z3376,(R Z7102 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R Z7466 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z4984,Z938,Z938⟩,⟨(R u7 Z1996 7),Z5594,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2732,(R (R Z6636 u40 40) u99 99),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z364 71),Z3882,(R Z7617 u99 99),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5136 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u99 99),Z5770,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2910,(R (R Z6804 u52 52) u82 82),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z581 76),Z4344,(R Z7808 u40 40),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),Z5294,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R Z6004 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3118 u122 122),(R Z6939 u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z705,Z4603,Z705,Z705⟩,⟨(R Z1763 u102 102),Z5492,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2507,(R Z6296 u82 82),Z2507,Z2507⟩,⟨Z3428,(R (R Z7156 u52 52) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3759,(R (R Z7512 u28 28) u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z5017,Z1025,Z1025⟩,⟨(R Z2077 u102 102),Z5622,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4082,Z7674,(R u65 Z421 65)⟩,⟨Z1217,(R Z5176 u84 84),Z1217,Z1217⟩,⟨Z2259,Z5805,Z2259,Z2259⟩,⟨Z2930,(R Z6840 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z597 76),(R Z4386 u93 93),(R (R Z7828 u52 52) u99 99),(R u76 Z597 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5424 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u63 Z2404 63),Z6072,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3207 126),(R Z6997 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4702,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5516 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2581 u52 52),(R Z6360 u82 82),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3500,(R (R Z7252 u28 28) u40 40),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7270 u52 52),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R (R Z4907 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1857,(R Z5523 u93 93),Z1857,Z1857⟩,⟨Z2598,(R (R Z6384 u40 40) u82 82),Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3776,(R (R Z7523 u28 28) u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5029,Z1046,Z1046⟩,⟨(R Z2082 u102 102),Z5628,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u62 Z2790 62),Z6715,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4108,(R Z7694 u28 28),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),Z5209,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2270,Z5818,Z2270,Z2270⟩,⟨(R u57 Z2946 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,(R Z4396 u93 93),Z7839,Z618⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5429 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u63 Z2415 63),(R Z6096 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7017 u40 40) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7333 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z4935,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u38 Z1874 38),(R Z5554 u93 93),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2644,Z6452,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R (R Z7566 u52 52) u82 82),(R u7 Z315 7)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨Z2141,Z5663,Z2141,Z2141⟩,⟨(R u63 Z2836 63),(R Z6743 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4182 u84 84),(R Z7732 u52 52),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5231 u93 93),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2288 76),Z5850,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6876 u40 40) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z655,Z4434,Z655,Z655⟩,⟨(R u1 Z1663 1),Z5450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6176,Z2461,Z2461⟩,⟨Z3335,Z7067,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R Z7418 u40 40),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4971 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1942 38),(R Z5577 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2706,(R Z6528 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R Z7594 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R Z5112 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z5703,Z2189,Z2189⟩,⟨(R Z2876 u127 127),(R Z6772 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z532,Z4318,(R (R Z7762 u28 28) u40 40),Z532⟩,⟨(R Z1392 u95 95),Z5256,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2336,Z5950,Z2336,Z2336⟩,⟨(R u121 Z3060 121),(R Z6912 u40 40),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4506,Z683,Z683⟩,⟨Z1740,Z5479,Z1740,Z1740⟩,⟨Z2495,Z6252,Z2495,Z2495⟩,⟨Z3386,(R Z7121 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z7473 u99 99),Z141⟩,⟨Z958,Z4989,Z958,Z958⟩,⟨(R u71 Z2018 71),Z5610,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2743 u61 61),(R Z6656 u40 40),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3903 u84 84),(R Z7628 u52 52),(R u71 Z369 71)⟩,⟨Z1195,(R Z5155 u84 84),Z1195,Z1195⟩,⟨(R Z2241 u99 99),Z5781,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2917,Z6814,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z586 76),Z4360,(R Z7815 u52 52),(R u76 Z586 76)⟩,⟨(R u31 Z1461 31),Z5301,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2367 62),(R Z6024 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5500,Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z6320,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,(R Z7197 u40 40),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7283 u40 40),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),(R Z4914 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1861,(R Z5528 u93 93),Z1861,Z1861⟩,⟨(R (R Z2611 u82 82) u122 122),Z6404,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨Z287,Z3784,(R (R (R Z7529 u28 28) u52 52) u82 82),Z287⟩,⟨Z1056,Z5036,Z1056,Z1056⟩,⟨(R u57 Z2095 57),Z5633,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z458,(R Z4132 u84 84),(R Z7707 u40 40),Z458⟩,⟨(R Z1233 u84 84),Z5216,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2275 76),Z5823,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,(R Z4405 u93 93),(R Z7849 u52 52),Z625⟩,⟨(R u31 Z1609 31),Z5435,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2431,Z6112,Z2431,Z2431⟩,⟨(R u126 Z3304 126),(R Z7028 u40 40),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7358 u28 28),(R u65 Z32 65)⟩,⟨Z811,Z4956,Z811,Z811⟩,⟨Z1885,(R Z5561 u93 93),Z1885,Z1885⟩,⟨(R Z2662 u99 99),(R Z6476 u40 40),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z320 71),Z3830,(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨Z1105,(R Z5089 u84 84),Z1105,Z1105⟩,⟨Z2161,Z5668,Z2161,Z2161⟩,⟨(R u63 Z2842 63),Z6747,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z484,(R Z4197 u93 93),(R Z7745 u28 28),Z484⟩,⟨(R u31 Z1353 31),Z5237,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z661,Z4444,Z661,Z661⟩,⟨(R u65 Z1692 65),Z5465,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6192,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3353,(R Z7075 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7439 u40 40),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R Z4975 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1949 38),(R Z5582 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2717 u84 84),(R Z6560 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,Z7608,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5119 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,Z5757,Z2200,Z2200⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z6786 u99 99),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4324,(R (R Z7766 u28 28) u52 52),(R u76 Z574 76)⟩,⟨(R u90 Z1424 90),Z5275,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6922 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z693,Z4566,Z693,Z693⟩,⟨Z1753,Z5484,Z1753,Z1753⟩,⟨Z2500,Z6272,Z2500,Z2500⟩,⟨Z3413,(R (R Z7135 u28 28) u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z164,Z3738,(R (R Z7491 u28 28) u82 82),Z164⟩,⟨(R Z968 u84 84),Z4996,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2061,Z5614,Z2061,Z2061⟩,⟨Z2769,Z6672,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z389 1),Z3939,(R Z7636 u99 99),(R u1 Z389 1)⟩,⟨Z1200,(R Z5163 u84 84),Z1200,Z1200⟩,⟨Z2245,Z5791,Z2245,Z2245⟩,⟨Z2923,Z6828,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z590 76),(R Z4370 u93 93),(R (R Z7821 u52 52) u99 99),(R u76 Z590 76)⟩,⟨(R u62 Z1510 62),Z5308,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),Z6040,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 Z3193 62),Z6978,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4658,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z5506,Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z6336,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,(R Z7217 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7293 u82 82),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R Z4923 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1865 u99 99),(R Z5543 u93 93),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2629,Z6420,Z2629,Z2629⟩⟩,⟨⟨(R Z296 u102 102),Z3803,(R (R Z7546 u82 82) u99 99),(R Z296 u102 102)⟩,⟨(R Z1074 u93 93),Z5040,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2119 121),Z5639,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,Z6731,Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4150 u84 84),(R Z7714 u99 99),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5222 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2279,Z5829,Z2279,Z2279⟩,⟨(R u121 Z2959 121),(R (R Z6864 u40 40) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4416 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1650,Z5439,Z1650,Z1650⟩,⟨Z2440,Z6128,Z2440,Z2440⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7378 u40 40) u99 99),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4960,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1911,(R Z5566 u93 93),Z1911,Z1911⟩,⟨Z2693,Z6492,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z325 71),Z3854,Z7584,(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),(R Z5098 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2175,Z5674,Z2175,Z2175⟩,⟨Z2855,Z6756,Z2855,Z2855⟩⟩,⟨⟨(R Z514 u12 12),Z4204,(R (R Z7750 u28 28) u99 99),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),Z5241,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u61 61),Z5890,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z667,Z4456,Z667,Z667⟩,⟨(R u65 Z1704 65),Z5469,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6220,Z2485,Z2485⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7451 u28 28) u52 52),Z88⟩,⟨Z919,Z4981,Z919,Z919⟩,⟨(R u7 Z1992 7),Z5590,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2723,Z6620,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z361 71),Z3879,(R Z7614 u99 99),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z5766,Z2210,Z2210⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z6799 u82 82) u99 99),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4336,(R Z7800 u99 99),(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5289,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2351 62),Z5984,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3114,(R Z6932 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z702 u94 94),Z4590,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1760 u102 102),Z5489,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2504,Z6284,Z2504,Z2504⟩,⟨Z3424,(R Z7150 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3756,(R (R Z7499 u52 52) u82 82),Z194⟩,⟨Z982,Z5014,Z982,Z982⟩,⟨Z2074,Z5619,Z2074,Z2074⟩,⟨(R u62 Z2774 62),(R Z6688 u40 40),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4068 u93 93),(R (R Z7650 u28 28) u52 52),(R u1 Z405 1)⟩,⟨Z1207,(R Z5169 u84 84),Z1207,Z1207⟩,⟨Z2253,Z5798,Z2253,Z2253⟩,⟨Z2927,(R Z6834 u40 40),Z2927,Z2927⟩⟩,⟨⟨(R u76 Z594 76),(R Z4376 u93 93),(R (R (R Z7825 u40 40) u52 52) u99 99),(R u76 Z594 76)⟩,⟨(R u31 Z1554 31),(R Z5421 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2396 u102 102),Z6056,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3198 126),(R Z6987 u40 40),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4674,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,(R Z5513 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2550 121),Z6348,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3489,(R Z7243 u40 40),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z7303,(R u65 Z24 65)⟩,⟨(R u76 Z797 76),Z4931,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1869 u99 99),(R Z5548 u93 93),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2634 u52 52),Z6436,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3809,(R (R Z7557 u40 40) u82 82),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5059 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5645,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2829,Z6737,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z476 90),(R Z4170 u84 84),(R Z7723 u40 40),(R u90 Z476 90)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z5835,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z2963 121),(R Z6868 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4429,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5445,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2451 u127 127),(R Z6152 u40 40),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3323,Z7055,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R (R Z7406 u40 40) u82 82),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4966 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u102 102),(R Z5570 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2698,(R Z6513 u40 40),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R (R Z7590 u28 28) u99 99),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u122 122),Z5689,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2872 u127 127),Z6760,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4244,(R Z7755 u28 28),(R u76 Z523 76)⟩,⟨(R Z1388 u95 95),Z5245,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2323,Z5910,Z2323,Z2323⟩,⟨(R u121 Z3047 121),Z6897,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z677,Z4482,Z677,Z677⟩,⟨(R u38 Z1724 38),Z5474,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2489,Z6236,Z2489,Z2489⟩,⟨Z3378,Z7106,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R Z7468 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z4985,Z940,Z940⟩,⟨(R u7 Z1997 7),Z5595,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2735,(R Z6640 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),Z3883,(R Z7623 u40 40),(R u71 Z365 71)⟩,⟨(R Z1177 u95 95),(R Z5148 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2237 u99 99),Z5771,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2911,(R Z6808 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z582 76),Z4348,(R Z7809 u40 40),(R u76 Z582 76)⟩,⟨(R u31 Z1449 31),Z5295,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2360 62),Z6008,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3119 u122 122),(R Z6941 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4610,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),Z5495,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2509 57),Z6300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,(R Z7163 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3760,(R (R Z7515 u82 82) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z5018,Z1027,Z1027⟩,⟨(R Z2078 u102 102),Z5623,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2783 62),(R Z6704 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4084,(R Z7689 u28 28),(R u65 Z422 65)⟩,⟨Z1222,(R Z5179 u84 84),Z1222,Z1222⟩,⟨(R Z2264 u12 12),Z5809,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z2935 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4388 u93 93),(R (R Z7830 u52 52) u99 99),(R u76 Z598 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5425 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2406,(R Z6076 u99 99),Z2406,Z2406⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6999 u28 28) u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z754 u95 95),Z4712,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1842 u52 52),(R Z5517 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2582 u52 52),(R (R Z6364 u28 28) u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3501,(R Z7253 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41248 ok41248)
