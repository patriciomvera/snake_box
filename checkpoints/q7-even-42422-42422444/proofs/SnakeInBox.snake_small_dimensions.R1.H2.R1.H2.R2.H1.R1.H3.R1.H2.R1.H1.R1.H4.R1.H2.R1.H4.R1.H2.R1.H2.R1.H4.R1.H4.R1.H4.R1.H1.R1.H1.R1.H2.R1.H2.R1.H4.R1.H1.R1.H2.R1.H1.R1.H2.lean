import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033524320) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 9150593979034708475980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 936859785516154954) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576454) (lf 1026930675532202056) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 8855256905078282829868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 6493920521460625080328) (lf 1728707) (lf 1728707)) (lf 3383707)) (node (node (lf 14026940557) (lf 15033171992) (lf 14026940557) (lf 14026940557)) (node (lf 16644513974) (lf 8633995060882726027318) (lf 16644513974) (lf 16644513974)) (node (lf 1843423) (lf 7231799293808627335180) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 18143888236565) (lf 1035913683047809052) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 123151745450048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584145509) (lf 7674593214670058078230) (lf 7584145509) (lf 7584145509)) (lf 3408249))) (node (node (node (lf 1597573) (lf 94567328645164) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 125357748158536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1117015860944044116) (lf 7449862223) (lf 7449862223)) (lf 132507057660081)) (node (node (lf 95118293082253) (lf 1117004867103031372) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433767) (lf 8412616112101741101100) (lf 1433767) (lf 1433767)) (node (lf 14966907031) (lf 6125039683181291503624) (lf 14966907031) (lf 14966907031)) (lf 3195157)) (node (node (lf 12013723795) (lf 1080966172666970136) (lf 12013723795) (lf 12013723795)) (node (lf 1532079) (lf 8855473083357955145782) (lf 1532079) (lf 1532079)) (node (lf 15101321377) (lf 909828289194442764) (lf 15101321377) (lf 15101321377)) (lf 3178833)) (node (node (lf 990879889489084556) (lf 9150503880653881835548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4899512329) (lf 1117024657037197376) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261609002) (lf 6272613645666841002010) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 123154362793995))) (node (node (node (lf 4630585349) (lf 1080963975187660854) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 15435874388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 9150621008329054142554) (lf 62127843418185) (lf 62127843418185)) (lf 1859763)) (node (node (lf 647199) (lf 1026940571136852058) (lf 647199) (lf 647199)) (node (lf 131953275027600) (lf 8265123224305089069100) (lf 131953275027600) (lf 131953275027600)) (node (lf 999920078253867210) (lf 7231916385199915925512) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 1117012562409111576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 8855337977568157040698) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 14966579355) (lf 9150620974244193681436) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 8412697192288196706376) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 7305658338692754096160) (lf 7315742797) (lf 7315742797)) (lf 125353654517784))) (node (node (node (lf 73735) (lf 9328820288) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 128658162139236) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 936836691275677728) (lf 132506252353741) (lf 132506252353741)) (lf 893021)) (node (node (lf 1695919) (lf 1080992562489983082) (lf 1695919) (lf 1695919)) (node (lf 12416491669) (lf 7379535399074901999670) (lf 12416491669) (lf 12416491669)) (node (lf 15101305051) (lf 5682263784414951669772) (lf 15101305051) (lf 15101305051)) (lf 3522861)) (node (node (lf 85232590957989897410068490) (lf 131951865233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 918844280247222336) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 7674755343157132083220) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457387)) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 9150620998433449492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8191246171619522560036) (lf 15906676909) (lf 15906676909)) (lf 1053928084040663068)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 1315106069256880132) (lf 688192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854107422429315212) (lf 8634112166567665778764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 8191291225207982391364) (lf 16040943791) (lf 16040943791))) (node (node (lf 352267) (lf 1080973869248479243) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 7674512142180183867400) (lf 46734814781461) (lf 46734814781461)) (lf 3260681)) (node (node (lf 11879587985) (lf 16107044888) (lf 11879587985) (lf 11879587985)) (node (lf 11585104750433446215706) (lf 1053942375477051446) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 900805693018800156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503777987) (lf 136347495596096) (lf 15503777987) (lf 15503777987)) (node (lf 7584145481) (lf 7305703369191469744150) (lf 7584145481) (lf 7584145481)) (lf 3539321))) (node (node (node (lf 1597575) (lf 1026915282369413164) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 1080990361923141716) (lf 16040730831) (lf 16040730831)) (lf 132507124760752)) (node (node (lf 112710479093893) (lf 123154631229524) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 9150485875051465343020) (lf 35737416622125) (lf 35737416622125)) (node (lf 2040009) (lf 7305631303900850290696) (lf 2040009) (lf 2040009)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 128649974513688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266796621982) (lf 1026922976333267002) (lf 102266796621982) (lf 102266796621982)) (node (lf 15101206689) (lf 7674755338759085572108) (lf 15101206689) (lf 15101206689)) (lf 3375445)) (node (node (lf 2214846491) (lf 1035913683047972892) (lf 2214846491) (lf 2214846491)) (node (lf 14027399367) (lf 8412634141893413404744) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962059) (lf 7674566195271317061658) (lf 131407411962059) (lf 131407411962059)) (lf 1105944))) (node (node (node (lf 4630814725) (lf 918836587893719098) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553310987325458780586000) (lf 9150621011627589025888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958565)) (node (node (lf 1187975) (lf 1080983766665396314) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 9150566939844758159404) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 936849886690279432) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309861)) (node (node (lf 13745439023113) (lf 1117021358502264856) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 9150503897146556252218) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993)) (node (node (lf 35736342732825) (lf 102266124582956) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 9150566955237920948296) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194605) (lf 7305703374689027883040) (lf 7584194605) (lf 7584194605)) (lf 131950455947288))) (node (node (node (lf 1122439) (lf 131950724382784) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 131956831289446) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 5460866824533992112136) (lf 123709085524113) (lf 123709085524113)) (lf 1941725)) (node (node (lf 2214731789) (lf 10469212184) (lf 2214731789) (lf 2214731789)) (node (lf 11946721428) (lf 1053942375476887606) (lf 11946721428) (lf 11946721428)) (node (lf 15101304989) (lf 6272559594774731063308) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 102814874558611) (lf 7379472334386467536924) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571875973) (lf 1026930672914726976) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 6493974572352735019030) (lf 7449927719) (lf 7449927719)) (lf 3309935)) (node (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939107644646129676) (lf 1008918473160163404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929895) (lf 7453367404769078444074) (lf 62129856929895) (lf 62129856929895)) (lf 11543863340)))) (node (node (node (node (lf 286739) (lf 16107044871) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 15435874368) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 9150666036628746534988) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 8191291226307494019142) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 900814488306450476) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509764628) (lf 6493929528659879837704) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195149)) (node (node (lf 1204243) (lf 981879282806915096) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 8634058111277509328950) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 121506840682651) (lf 8486403079600620503068) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453701) (lf 1117012562409111616) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121000009) (lf 7305793441184017317910) (lf 8121000009) (lf 8121000009)) (lf 3391869))) (node (node (node (lf 1335443) (lf 1080958477897957420) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 125358016593996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1117024657037197396) (lf 14966972615) (lf 14966972615)) (lf 974931)) (node (node (lf 7527046280383705464964) (lf 126453166162004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 8412634126500250615852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 6493992579054663139336) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 10182728842672787832836) (lf 1026930672914726936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926222913568) (lf 1116994970222854202) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 7674521155976508391444) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 6375596059) (lf 8855419025868775440412) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 981894675970031688) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458690250) (lf 7305793443383040573466) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 112159514787864))) (node (node (node (lf 13221568645) (lf 1035930178205564986) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 131956025983066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858317001) (lf 9150639028225121796196) (lf 114912858317001) (lf 114912858317001)) (lf 7986798647)) (node (node (lf 1302667) (lf 1080987065200279648) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 8634103141776224976940) (lf 12550856883) (lf 12550856883)) (node (lf 6241869901) (lf 8191237149027105013768) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 1261025489527685128) (lf 10469507100) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 6493992585651732906004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461)) (node (node (lf 53330676293657) (lf 11543412780) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478226456714) (lf 8855446071655795523656) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177963) (lf 7674728328156437577760) (lf 16175177963) (lf 16175177963)) (lf 774704907143184412))) (node (node (node (lf 9739988966106397196292) (lf 918844284475113544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 8265082710607389065360) (lf 6051162634893771505672) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3187075)) (node (node (lf 3288473609) (lf 11543085080) (lf 3288473609) (lf 3288473609)) (node (lf 12416639143) (lf 8265042165009354391606) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034767) (lf 7305577262904345001996) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 120409073901723) (lf 9150404801462079504412) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 1117002666804314176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526567) (lf 7674566193072293806102) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1117004865827668044) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143398363182) (lf 7453376415266868084784) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 13422878792)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 112163608428616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1117012562409111636) (lf 6375989323) (lf 6375989323)) (lf 7583965233)) (node (node (lf 80999653353768227677749252) (lf 1053954472319729740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 7527172396562072010796) (lf 16040468655) (lf 16040468655)) (node (lf 1827015) (lf 7674521149379438624776) (lf 1827015) (lf 1827015)) (lf 3244303)) (node (node (lf 10403094675) (lf 1080963973643681816) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 8486529194683838267446) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211)) (node (node (lf 121506840682645) (lf 918820091528314908) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120453641) (lf 1080990361923141696) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 7674737329858134196246) (lf 1925227) (lf 1925227)) (lf 3506557))) (node (node (node (lf 1089541) (lf 918834388602028086) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 8634103167064992415834) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 253963) (lf 136348502523988) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 9150503889449974857772) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584816600607743361050) (lf 7674593206973476683784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326235)) (node (node (lf 1237015) (lf 1080976068271767576) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8265042167208377647162) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 7453178241490100633620) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 1319071) (lf 8855446047466539712540) (lf 1319071) (lf 1319071)) (node (lf 58829979623499) (lf 1053952271081701448) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7674584212968361459744) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 119856096296984))) (node (node (node (lf 11074183301) (lf 1116994971498381370) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 128657893703776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 720657312494387220) (lf 132506252353743) (lf 132506252353743)) (lf 1007723)) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8855473077860397006892) (lf 12550824083) (lf 12550824083)) (node (lf 6510321693) (lf 8191246156226359771144) (lf 6510321693) (lf 6510321693)) (lf 3195179)) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128261) (lf 8855473085556978401338) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307497435301) (lf 7453367392674450538516) (lf 130307497435301) (lf 130307497435301)) (lf 3309929)) (node (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 8855464086054305038408) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 7674755349754201849888) (lf 16175177957) (lf 16175177957)) (lf 981870490002604060))) (node (node (node (lf 79174032212100) (lf 1008916276754251848) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 8043600165833586163756) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609772716176) (lf 7305541231908302716936) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3318163)) (node (node (lf 5436219409) (lf 13422362648) (lf 5436219409) (lf 5436219409)) (node (lf 12282388631) (lf 918834385179476022) (lf 12282388631) (lf 12282388631)) (node (lf 1576312652513787934) (lf 8781316788803793485836) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 8855274910680699322396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12027628456416746422278) (lf 1035940071326974016) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857387704486) (lf 6493992586751244533782) (lf 130857387704486) (lf 130857387704486)) (lf 3506547)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 9150566957436944203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 891820490707484740) (lf 132507192090831) (lf 132507192090831)) (lf 1138772))))) (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 8634103159368411021388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 7674737355146901635140) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 837764092986343468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 828743704423596040) (lf 1728659) (lf 1728659)) (lf 3178761)) (node (node (lf 10805715081) (lf 15301640216) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 8855355989767643299894) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 7453160222693544607756) (lf 15101321423) (lf 15101321423)) (lf 3473729)) (node (node (lf 18143888236557) (lf 1080949679992602652) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007083520195) (lf 126450682986560) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121016421) (lf 8191102048734865047574) (lf 8121016421) (lf 8121016421)) (lf 3424633))) (node (node (node (lf 1138823) (lf 900814492534374444) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 126457259802696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 1053967664244621396) (lf 14027448523) (lf 14027448523)) (lf 132507124990160)) (node (node (lf 112710479126669) (lf 119855827861588) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 16040452263) (lf 16040452263)) (node (lf 122059885166742) (lf 6493974564656153624584) (lf 122059885166742) (lf 122059885166742)) (lf 3162391)) (node (node (lf 14161207443) (lf 1116994970222805016) (lf 14161207443) (lf 14161207443)) (node (lf 1532063) (lf 8855491097756464660534) (lf 1532063) (lf 1532063)) (node (lf 15101305041) (lf 936849886958714892) (lf 15101305041) (lf 15101305041)) (lf 3244369)) (node (node (lf 990878240020267148) (lf 981870486714220572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416009) (lf 918844280784126024) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261412394) (lf 6493974574551758274586) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 136348502523915))) (node (node (node (lf 1409392645) (lf 1080963975456096310) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 15704342612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8855491117547673960538) (lf 62128917192781) (lf 62128917192781)) (lf 1728691)) (node (node (lf 647215) (lf 1035947770391609434) (lf 647215) (lf 647215)) (node (lf 131953275011216) (lf 8486484153190006341676) (lf 131953275011216) (lf 131953275011216)) (node (lf 999920078253867162) (lf 7305703361494888349704) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 12282159251) (lf 1035951066443415576) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 9150485882748046737466) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 1302679) (lf 8855491083462813499420) (lf 1302679) (lf 1302679)) (node (lf 120410416455883) (lf 8486484168583169130568) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 7674593220167616217120) (lf 7315742765) (lf 7315742765)) (lf 126452897726488))) (node (node (node (lf 188423) (lf 119856096297024) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 131956697071716) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085556881) (lf 936836691678330912) (lf 123709085556881) (lf 123709085556881)) (lf 892989)) (node (node (lf 7600842271574581133446) (lf 1080992562758418538) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 8855274924974350483510) (lf 12349489316) (lf 12349489316)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (lf 3178801)) (node (node (lf 87421711769747) (lf 136349911810076) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311491) (lf 109956800512064) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757741613220) (lf 7674539171474529533974) (lf 129757741613220) (lf 129757741613220)) (lf 3506539)) (node (node (lf 123156108132496) (lf 112162400469046) (lf 123156108132496) (lf 123156108132496)) (node (lf 59928551661581) (lf 8855491107652069310536) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 7674737338654227218470) (lf 15906480301) (lf 15906480301)) (lf 1080949681536499740)))) (node (node (node (node (lf 155659) (lf 15436177510) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 14630469696) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898083468) (lf 8855473095452583051340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 8781587035567761784900) (lf 16040911055) (lf 16040911055))) (node (node (lf 614411) (lf 1117002667811340360) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8633913990591875072044) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879364) (lf 8191020976244990836744) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293449)) (node (node (lf 14027071633) (lf 16643981336) (lf 14027071633) (lf 14027071633)) (node (lf 12550824107) (lf 1080963973643927606) (lf 12550824107) (lf 12550824107)) (node (lf 14967070879) (lf 7305604284502109274124) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 85837127663781805736280076) (lf 8043681221830785957916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503843527) (lf 1008926169741606976) (lf 15503843527) (lf 15503843527)) (node (lf 8121016393) (lf 7674638250666331865110) (lf 8121016393) (lf 8121016393)) (lf 3187075))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 13690896460) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1117019159478976596) (lf 13893198023) (lf 13893198023)) (lf 132506990543024)) (node (node (lf 112711552966797) (lf 125353386082388) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 918828887621337132) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950537) (lf 7674566185375712411656) (lf 16711950537) (lf 16711950537)) (lf 3293463)) (node (node (lf 1220629) (lf 136347495432216) (lf 1220629) (lf 1220629)) (node (lf 175926223011888) (lf 1035930175722225722) (lf 175926223011888) (lf 175926223011888)) (node (lf 1013431976714698912) (lf 6124994653782087483412) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829)) (node (node (lf 2214846487) (lf 1080949679992766492) (lf 2214846487) (lf 2214846487)) (node (lf 114912455614601) (lf 8633995070778330677320) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 8781370839695903424538) (lf 131407411962027) (lf 131407411962027)) (lf 1138712))) (node (node (node (lf 9463472261) (lf 102263910203450) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901283135817486237712) (lf 9150639026026098540640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958549)) (node (node (lf 1302673) (lf 1117012563415990362) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 8634085127377715462188) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 7305793433487435923464) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 18143619768329) (lf 1117024657037197336) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 1080966172667183162) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7453205263087864905748) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 53328528777241) (lf 11543248940) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 8412724213885960978504) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693645) (lf 882806692772347936) (lf 7315693645) (lf 7315693645)) (lf 136348502523928))) (node (node (node (lf 1237127) (lf 136348502523968) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 136354877866086) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178546321) (lf 5534653800828964536328) (lf 132505178546321) (lf 132505178546321)) (lf 1933532)) (node (node (lf 3288473613) (lf 837755296490422296) (lf 3288473613) (lf 3288473613)) (node (lf 12349374612) (lf 1080963973643763766) (lf 12349374612) (lf 12349374612)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 120407060603027) (lf 8855211860285916020764) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 1035937872303685696) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 828750302432985110) (lf 6912794663) (lf 6912794663)) (lf 3342703)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114897932) (lf 1035940071327039564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666995246) (lf 7674737340853250474026) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 12483387450)))) (node (node (node (node (lf 548883) (lf 16107233392) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 15704342592) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1008926169741606996) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 8781587036667273412678) (lf 7584211025) (lf 7584211025))) (node (node (lf 1663115) (lf 1008918475777507404) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1053936877918748716) (lf 11879702699) (lf 11879702699)) (node (lf 1827027) (lf 828744803935240200) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 1543675923) (lf 1053936877918584856) (lf 1543675923) (lf 1543675923)) (node (lf 4362575931) (lf 8855419040162426601526) (lf 4362575931) (lf 4362575931)) (node (lf 53332689952801) (lf 7305631306099873546252) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 86322065875085) (lf 8633977032190565351452) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 1080987063388209216) (lf 4899528773) (lf 4899528773)) (node (lf 8121098313) (lf 7453367393773962166294) (lf 8121098313) (lf 8121098313)) (lf 3416479))) (node (node (node (lf 1597587) (lf 1116987274648551468) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 126457528238156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 8634085152666482901082) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 253969) (lf 128652189450324) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 8486421102795223040044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608357357961290) (lf 828753600028393480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195163)) (node (node (lf 10537312403) (lf 1035937872303685656) (lf 10537312403) (lf 10537312403)) (node (lf 1441187618913386528) (lf 7527172404258653405242) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181492323) (lf 5903651739295679725588) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 14027399305) (lf 1008916274136907848) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458690218) (lf 7674737332057157451802) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9060384792))) (node (node (node (lf 10000375941) (lf 1053944576715079738) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 136354072559706) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 9150666049822886068324) (lf 123709085573325) (lf 123709085573325)) (lf 2039929)) (node (node (lf 1433739) (lf 1117015861950873696) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 8855464070661142249516) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 8781532959386884407304) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 1261025489527668744) (lf 109961632350236) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 55530505183301) (lf 8634103149472806371386) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681093) (lf 6494019607249497178132) (lf 130307497681093) (lf 130307497681093)) (lf 3391845)) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478159274122) (lf 9150593976835685220424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 8191237162221244547104) (lf 15906726117) (lf 15906726117)) (lf 837755301926486044))) (node (node (node (lf 79791760533807327459983364) (lf 109960223162440) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 819749694476828716) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855378520966094717072) (lf 6272523563778688778248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195139)) (node (node (lf 5435957257) (lf 12214255640) (lf 5435957257) (lf 5435957257)) (node (lf 12416639127) (lf 8412616117599299239990) (lf 12416639127) (lf 12416639127)) (node (lf 53332690034719) (lf 7453151215494289850380) (lf 53332690034719) (lf 53332690034719)) (lf 3440955)) (node (node (lf 120409073868947) (lf 837755296893321244) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026930679425286276) (lf 112155823800384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 127008828350631) (lf 8191075027137100775446) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 12013838499) (lf 12482773050) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 7674737344151785357360) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13422911560)))) (node (node (node (node (lf 1138821) (lf 819749699241558060) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 13422461000) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1026943867054456916) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510795824)) (node (node (lf 81000833945388945089052676) (lf 1080976069815566412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 900814489111822380) (lf 11745452199) (lf 11745452199)) (node (lf 1826967) (lf 5903651732698609958920) (lf 1826967) (lf 1826967)) (lf 3260687)) (node (node (lf 12013707411) (lf 1116992771199516696) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 8634103147273783115830) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323032608) (lf 7305703363693911605260) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3342667)) (node (node (lf 121506572181645) (lf 8265060165114212745244) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899528713) (lf 1117019159478976576) (lf 4899528713) (lf 4899528713)) (node (lf 59930564976683) (lf 8191246163922941165590) (lf 59930564976683) (lf 59930564976683)) (lf 3539325))) (node (node (node (lf 872488965) (lf 100064618512438) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 14630469716) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412361) (lf 8855464095949909688410) (lf 53331750412361) (lf 53331750412361)) (lf 679987)) (node (node (lf 385035) (lf 136348770959444) (lf 385035) (lf 385035)) (node (lf 131953275027628) (lf 1008900880974118956) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610245066955) (lf 6494019600652427411464) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 30238650343447) (lf 1117004865827602456) (lf 30238650343447) (lf 30238650343447)) (node (lf 13356277955) (lf 8412616119798322495546) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7674539170375017906196) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 99740291179273090748661770) (lf 1080973869248577608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 6494001599448057430048) (lf 1941613) (lf 1941613)) (lf 123154362794008))) (node (node (node (lf 13221666949) (lf 109955995140103) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 792721503199559712) (lf 123709085556937) (lf 123709085556937)) (lf 1007707)) (node (node (lf 1695879) (lf 1080990363466727526) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 8855491092258906521644) (lf 12416606373) (lf 12416606373)) (node (lf 6241820749) (lf 8781541966586139164680) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 50031738707987) (lf 125354795368476) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021381) (lf 8855491099955487916090) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741859012) (lf 7674728321559367811092) (lf 129757741859012) (lf 129757741859012)) (lf 3359083)) (node (node (lf 88521290514576) (lf 128654404042796) (lf 88521290514576) (lf 88521290514576)) (node (lf 59928551710789) (lf 9150611991234194735176) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177933) (lf 7305793448880598712356) (lf 16175177933) (lf 16175177933)) (lf 1008892087498440732))) (node (node (node (lf 900799099506311300) (lf 1026930672914726919) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 8264961094718503436332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 9731940489) (lf 13690830872) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 8043699250522946633782) (lf 100617327796375) (lf 100617327796375)) (node (lf 1576312102422429726) (lf 6051207673089068548108) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 9150422815860589019164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1053954470104891456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008761233574) (lf 828753600967917590) (lf 127008761233574) (lf 127008761233574)) (lf 3539315)) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 8486511192379956658252) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090799) (lf 909834889216999492) (lf 132507192090799) (lf 132507192090799)) (lf 14630838362))))) (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 155653) (lf 155653)) (node (lf 1315075282931302404) (lf 13422362688) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707800064226900869260) (lf 8855464088253328293964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943847) (lf 8191246189211708604484) (lf 16040943847) (lf 16040943847))) (node (node (lf 106507) (lf 1080973869248479239) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 7379535393577343860780) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7231790284410349322248) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 11879456905) (lf 15435874328) (lf 11879456905) (lf 11879456905)) (node (lf 11585104750433446281258) (lf 1026920777310175286) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1827035) (lf 7674521151578461880332) (lf 1827035) (lf 1827035)) (lf 3506497)) (node (node (lf 15944730714125) (lf 1116978477548437532) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 128649974677568) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040457) (lf 6494019608349008805910) (lf 6913040457) (lf 6913040457)) (lf 3449251))) (node (node (node (lf 1204359) (lf 94567328809004) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 128656283091016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 1117018059967332436) (lf 14027448519) (lf 14027448519)) (lf 132507124990128)) (node (node (lf 112711552868493) (lf 119856096297044) (lf 112711552868493) (lf 112711552868493)) (node (lf 1958063) (lf 8633977040986658373676) (lf 1958063) (lf 1958063)) (node (lf 1843401) (lf 828750301493461000) (lf 1843401) (lf 1843401)) (lf 3211543)) (node (node (lf 12013756563) (lf 109955995140120) (lf 12013756563) (lf 12013756563)) (node (lf 1499311) (lf 9150666024534118629430) (lf 1499311) (lf 1499311)) (node (lf 15101304993) (lf 7305793435686459179020) (lf 15101304993) (lf 15101304993)) (lf 3293521)) (node (node (lf 990879889489035404) (lf 1008892084881096732) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912455614661) (lf 8043699260418551283784) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288167125515646877738) (lf 7305631313796454940698) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85770966892568))) (node (node (node (lf 4630618117) (lf 102263910039610) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 16107044948) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192777) (lf 9150639022727563657306) (lf 62128917192777) (lf 62128917192777)) (lf 15168323762)) (node (node (lf 81605370723245044590002182) (lf 1053962168901124186) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 882806691161735176) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178789)) (node (node (lf 819742003734659206) (lf 1117019159478976536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 828750302298767380) (lf 15772442819) (lf 15772442819)) (lf 3375457)) (node (node (lf 1826975) (lf 9150638988642703196188) (lf 1826975) (lf 1826975)) (node (lf 120410282221763) (lf 8634058121173113978952) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194661) (lf 7305676353091263610912) (lf 7584194661) (lf 7584194661)) (lf 126453166161944))) (node (node (node (lf 319495) (lf 125353654517824) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 136354743648356) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 909823889604427824) (lf 132505178579089) (lf 132505178579089)) (lf 761917)) (node (node (lf 1187857) (lf 1117021359777448042) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 918834384642506806) (lf 12349489300) (lf 12349489300)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (lf 3211569)) (node (node (lf 102815008792731) (lf 6862963500321660567580) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 981894675969933376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 6051252714582900473878) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 123156108116112) (lf 12214501430) (lf 123156108116112) (lf 123156108116112)) (node (lf 100344827939109294114947140) (lf 9150639012831959007304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 7305703380186586021930) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080949681804935196)))) (node (node (node (node (lf 286731) (lf 15704580202) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 15033172032) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 8855491109851092566092) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7674755370644922777670) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155211) (lf 112159246417996) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8855274919476792344620) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879316) (lf 5903633718300100444168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326217)) (node (node (lf 14027202705) (lf 900814488306286616) (lf 14027202705) (lf 14027202705)) (node (lf 12550824091) (lf 8265123229802647207990) (lf 12550824091) (lf 12550824091)) (node (lf 1827023) (lf 7453178237092054122508) (lf 1827023) (lf 1827023)) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 8265042150715703230492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 1053962166686400576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121098341) (lf 8781442895090918227990) (lf 8121098341) (lf 8121098341)) (lf 3219847))) (node (node (node (lf 1335435) (lf 1053936880133685292) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 119860458373196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1080992560946430036) (lf 14966972619) (lf 14966972619)) (lf 1007735)) (node (node (lf 6346382602072256233604) (lf 125353654517844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8043699245025388494892) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644833480) (lf 8191075019440519381000) (lf 16644833480) (lf 16644833480)) (lf 3326231)) (node (node (lf 46731190542357) (lf 109956800512024) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223011872) (lf 1053944574500143162) (lf 175926223011872) (lf 175926223011872)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 6375612447) (lf 1116978477548601372) (lf 6375612447) (lf 6375612447)) (node (lf 13490512009) (lf 8855355999663247949896) (lf 13490512009) (lf 13490512009)) (node (lf 131407411765419) (lf 6494019610548032061466) (lf 131407411765419) (lf 131407411765419)) (lf 94567060045848))) (node (node (node (lf 10000343173) (lf 981886982677020730) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298487312) (lf 9150666047623862812768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147495)) (node (node (lf 1433745) (lf 1117012563684425818) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 8855446056262632734764) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 7453367386077380771848) (lf 6510321755) (lf 6510321755)) (lf 3211559)) (node (node (lf 18143619751945) (lf 94568469331996) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 8634058113476532584506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693637) (lf 7674566191972782178324) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 8486511190180933402696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 891813892027105312) (lf 7315693613) (lf 7315693613)) (lf 10470088732))) (node (node (node (lf 1368199) (lf 136348770959424) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 131957099724906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 5682227753418909384712) (lf 132506252353681) (lf 132506252353681)) (lf 1958111)) (node (node (lf 5435957261) (lf 85766202163224) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1116992771199598646) (lf 1499191) (lf 1499191)) (node (lf 1008927827197264028) (lf 828743704692031500) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3408183)) (node (node (lf 120409073885339) (lf 9150359765465805717532) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878649893058) (lf 1053952271081603136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029808136231) (lf 7231844335302459260950) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 1053954470104957004) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 8781541985277836836906) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1105984)))) (node (node (node (node (lf 548899) (lf 16107266160) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 16107044928) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1053962166686400596) (lf 7449747535) (lf 7449747535)) (lf 7584210993)) (node (node (lf 1155085) (lf 1026932874287022156) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1080958476085624876) (lf 11879702695) (lf 11879702695)) (node (lf 1728711) (lf 7231799291609604079624) (lf 1728711) (lf 1728711)) (lf 3162383)) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 8412724203990356328502) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457348688) (lf 7453205258689818394636) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511)) (node (node (lf 121506572230805) (lf 8855337961075482624028) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 1117015860944044096) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605658701896) (lf 7674728322658879438870) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3441021))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 128656551526476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 8855446081551400173658) (lf 16040845519) (lf 16040845519)) (lf 1007699)) (node (node (lf 385041) (lf 131950455947348) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 8633995055385167888428) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357961242) (lf 7231871349203642138632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244315)) (node (node (lf 10537312389) (lf 1080973869248479256) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 900822185693216826) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 6272586620770541846548) (lf 7181459523) (lf 7181459523)) (lf 3359067)) (node (node (lf 10805829787) (lf 8412724189696705167388) (lf 10805829787) (lf 10805829787)) (node (lf 936859236700815496) (lf 1026930672914825288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458493610) (lf 6125057710773940551712) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9328820248))) (node (node (node (lf 11074117765) (lf 1080966174210916410) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 125359358771296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 8855491124144743727206) (lf 132505178595533) (lf 132505178595533)) (lf 206716307161204)) (node (node (lf 1695883) (lf 1117015862219309152) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 7453376393276635529224) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 7453250299084138692628) (lf 130307497681061) (lf 130307497681061)) (lf 3424613)) (node (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 8486529204579442917448) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 7674737335355692335136) (lf 15906726093) (lf 15906726093)) (lf 918820095219302428))) (node (node (node (lf 9740205138888510980100) (lf 109960491597896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 7379517379178834346028) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966672) (lf 6493884492663606050824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227907)) (node (node (lf 3288604689) (lf 12482723864) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 8486403093894271664182) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473723)) (node (node (lf 6862900449933387776138) (lf 7379535384781250838556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026932878448541828) (lf 981896874993221696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 6125057705276382412822) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 8634058123372137234508) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192090855) (lf 8781541988576371720240) (lf 132507192090855) (lf 132507192090855)) (lf 13691347020)))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1035951066443415636) (lf 6375989319) (lf 6375989319)) (lf 132507192107217)) (node (node (lf 81000834017446539126980612) (lf 1080976070084001868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433771) (lf 8043681230626878980140) (lf 1433771) (lf 1433771)) (node (lf 1630359) (lf 7305604282303086018568) (lf 1630359) (lf 1630359)) (lf 3293455)) (node (node (lf 14161191059) (lf 102258876825624) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 8855464076158700388406) (lf 4094009373) (lf 4094009373)) (node (lf 15101321437) (lf 7453277316283856453644) (lf 15101321437) (lf 15101321437)) (lf 3457357)) (node (node (lf 720662262378037388) (lf 8486421093999130017820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436416069) (lf 1080992560946430016) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 7674755344256643710998) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1035927978913873974) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 15033172052) (lf 58827831861283) (lf 58827831861283)) (node (lf 62127843434569) (lf 9150612001129799385178) (lf 62127843434569) (lf 62127843434569)) (lf 111830139851395718072385586)) (node (node (lf 385031) (lf 1008926172358901850) (lf 385031) (lf 385031)) (node (lf 1080961229026328720) (lf 1053936877918912556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 7305676339897124077576) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 84022336846697872777953286) (lf 136347495596056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 8486403096093294919738) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 10671579287) (lf 9150611967044938924060) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385855918090) (lf 1117002666804412488) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194667) (lf 828753601639006240) (lf 7584194667) (lf 7584194667)) (lf 123154631229464))) (node (node (node (lf 13221798021) (lf 109960223064128) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579145) (lf 882793496149786656) (lf 132505178579145) (lf 132505178579145)) (lf 1007675)) (node (node (lf 1433759) (lf 1080990363735162982) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 9150638997438796218412) (lf 12416606357) (lf 12416606357)) (node (lf 6241820701) (lf 7674755336560062316552) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 9150639005135377612858) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741858980) (lf 7674737328758622568468) (lf 129757741858980) (lf 129757741858980)) (lf 3391851)) (node (node (lf 1008894837821505680) (lf 131952938975276) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 8634112164368642523208) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 7674728330355460833316) (lf 16175177901) (lf 16175177901)) (lf 1008892087766876188))) (node (node (node (lf 900799099506311300) (lf 1026930675263766600) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 8412535047308448284716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 7674476113383164837896) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 10805715085) (lf 688152) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 8412634131997808754742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321435) (lf 6272568601973985820684) (lf 15101321435) (lf 15101321435)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 900805692213428252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027736542807803314182) (lf 1080976068271767616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857387475110) (lf 7231871356900223533078) (lf 130857387475110) (lf 130857387475110)) (lf 3252619)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 8634085144969901506636) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 936856486981271620) (lf 16175194343) (lf 16175194343)) (lf 14630871130))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 13690830912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898132620) (lf 9150611993433217990732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 7674755369545411149892) (lf 16040943823) (lf 16040943823))) (node (node (lf 221195) (lf 1080973870792310856) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 837764094328520748) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7305577260705321746440) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 14026940553) (lf 15704342552) (lf 14026940553) (lf 14026940553)) (node (lf 11585104750433446281242) (lf 1035927976699134006) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967070879) (lf 5903651734897633214476) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 18143888187405) (lf 7527172387765978988572) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503794375) (lf 131948912214080) (lf 15503794375) (lf 15503794375)) (node (lf 8121098343) (lf 7231916392896497319958) (lf 8121098343) (lf 8121098343)) (lf 3506553))) (node (node (node (lf 1335431) (lf 981879286095626284) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 131954818023496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1053968763756265556) (lf 14966989007) (lf 14966989007)) (lf 1085498367919390896)) (node (node (lf 95118293049477) (lf 123154362794068) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8855337969871575646252) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 7231844327605877866504) (lf 2040033) (lf 2040033)) (lf 3227927)) (node (node (lf 14161240211) (lf 119852807749656) (lf 14161240211) (lf 14161240211)) (node (lf 1499295) (lf 900822184887844922) (lf 1499295) (lf 1499295)) (node (lf 123709890896033) (lf 7674737324360576057356) (lf 123709890896033) (lf 123709890896033)) (lf 3342673)) (node (node (lf 1302559) (lf 1026906483659014172) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 8265060189303468556360) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245291) (lf 7453205266386399789082) (lf 131407546245291) (lf 131407546245291)) (lf 85771235328024))) (node (node (node (lf 4630683653) (lf 900822189384204346) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 16643981396) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298487368) (lf 9150666044325327929434) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 991349)) (node (node (lf 1187979) (lf 1080983766396960858) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 990912328639266970) (lf 891813890416492552) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 18143619768341) (lf 1080992560946429976) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 8855355991966666555450) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7231844334202947633172) (lf 15772442787) (lf 15772442787)) (lf 3408225)) (node (node (lf 1318945) (lf 9150666010240467468316) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 8855419050058031251528) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194637) (lf 7453250305681208459296) (lf 7584194637) (lf 7584194637)) (lf 128652189450264))) (node (node (node (lf 581639) (lf 131950455947328) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 128658296356966) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353737) (lf 936845487368699952) (lf 132506252353737) (lf 132506252353737)) (lf 14020074998952721350716)) (node (node (lf 1140957193) (lf 1117024658043895920) (lf 1140957193) (lf 1140957193)) (node (lf 101167016476820) (lf 1008906378532094006) (lf 101167016476820) (lf 101167016476820)) (node (lf 15101305037) (lf 6124985642184786214924) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 120407194837147) (lf 774704902110019612) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342661) (lf 1008916274136809536) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 6125039690877872898070) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947084) (lf 981896874993287244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 909828291207708714) (lf 1957999) (lf 1957999)) (lf 1116978478823964700)))) (node (node (node (node (lf 548875) (lf 15704612970) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 15301640256) (lf 15369281699) (lf 15369281699)) (node (lf 5436465227) (lf 9150639015030982262860) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 8781560015069509140550) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269899) (lf 112159514853452) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 6124994647185017716744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765)) (node (node (lf 7674638256168252833928) (lf 918828887084204056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550758555) (lf 8412697182392592056374) (lf 12550758555) (lf 12550758555)) (node (lf 1826975) (lf 6125039685380314759180) (lf 1826975) (lf 1826975)) (lf 3211591)) (node (node (lf 88521223397525) (lf 8412616103305648078876) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 1080983764853276736) (lf 1646665) (lf 1646665)) (node (lf 7584129097) (lf 891813891356016662) (lf 7584129097) (lf 7584129097)) (lf 3375485))) (node (node (node (lf 1597579) (lf 1080958477629521964) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1117021358502264916) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 7526974222789667537028) (lf 126452897726548) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 8265060173910305767468) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 6272631650169745866760) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 46730922074117) (lf 981894675969933336) (lf 46730922074117) (lf 46730922074117)) (node (lf 1441187618913386528) (lf 1080966172667019322) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 14027399365) (lf 9150503904843137646664) (lf 14027399365) (lf 14027399365)) (node (lf 129207851638955) (lf 891813891624452122) (lf 129207851638955) (lf 129207851638955)) (lf 109960223064088))) (node (node (node (lf 11074084997) (lf 1026922978950807610) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901350691461298454544) (lf 8855491123045232099428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121147447)) (node (node (lf 1695889) (lf 1035951068658057312) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 9150593961442522431532) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 7674728314962298044424) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 102265050841116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549)) (lf 3539297)) (node (node (lf 35736342700049) (lf 112161729380396) (lf 35736342700049) (lf 35736342700049)) (node (lf 8634004080183119200394) (lf 8634085142770878251080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 7305793446681575456800) (lf 7315497005) (lf 7315497005)) (lf 10470121500))) (node (node (node (lf 1630343) (lf 918844284206678088) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 136355146301546) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609906966728) (lf 5903588682303826657288) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1949918)) (node (node (lf 2214731785) (lf 1035913683047514136) (lf 2214731785) (lf 2214731785)) (node (lf 1396180759362289702) (lf 7527172402059630149686) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 120407194820755) (lf 8855256896282189807644) (lf 120407194820755) (lf 120407194820755)) (node (lf 918844288368394372) (lf 1080973869248479296) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526599) (lf 7305631311597431685142) (lf 131407143526599) (lf 131407143526599)) (lf 3457393)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 1080976068271833164) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666798638) (lf 7305793455477668479024) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1138752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 16643981376) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 1080983764853276756) (lf 5302214727) (lf 5302214727)) (lf 62129856716849)) (node (node (lf 42334217805837) (lf 1026932874555457612) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450159) (lf 1116987273641459756) (lf 1450159) (lf 1450159)) (node (lf 1728663) (lf 7305586267904576503816) (lf 1728663) (lf 1728663)) (lf 3211535)) (node (node (lf 10134659219) (lf 900819985864507416) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 8855446061760190873654) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457348640) (lf 7674566187574735667212) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342663)) (node (node (lf 121506572230797) (lf 9150485866255372320796) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436416071) (lf 1117018059967332416) (lf 5436416071) (lf 5436416071)) (node (lf 1621357445350457416) (lf 8191237156723686408214) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 9150593986731289870426) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811091)) (node (node (lf 647185) (lf 131950724382804) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 8855355984270085161004) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608357357895706) (lf 7305658325498614562824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277083)) (node (node (lf 85771907383428) (lf 1117002666804314136) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 8043681238323460374586) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7305604288900155785236) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 1035937872303784008) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 7305649331493499338784) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 119855827861528))) (node (node (node (lf 13221601413) (lf 1080966174479351866) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 126458870415456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595529) (lf 9150666053121420951658) (lf 132505178595529) (lf 132505178595529)) (lf 2039992)) (node (node (lf 1302663) (lf 1035953267681312868) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 8634112148975479734316) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 7674737322161552801800) (lf 6510321741) (lf 6510321741)) (lf 3162411)) (node (node (lf 50031738724379) (lf 10469670940) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 8634112156672061128762) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 7305793440084505690132) (lf 125909316706469) (lf 125909316706469)) (lf 3506533)) (node (node (lf 123705863954589) (lf 125355869110316) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 8634103157169387765832) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 8191246169420499304480) (lf 15906726061) (lf 15906726061)) (lf 85771235786780))) (node (node (node (lf 9740205143287027277830) (lf 981894678989979720) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 7527091331768779194412) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 7231754255613330292744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3252619)) (node (node (lf 5436088337) (lf 524312) (lf 5436088337) (lf 5436088337)) (node (lf 12282388647) (lf 8855337975369133785142) (lf 12282388647) (lf 12282388647)) (node (lf 12913153249393756454942) (lf 8191020978444014092300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 8412553052910864777244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026932878649892996) (lf 1008918473160097856) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130857387704518) (lf 6272631657866327261206) (lf 130857387704518) (lf 130857387704518)) (lf 3424627)) (node (node (lf 11476983971) (lf 12482936890) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 8855419052257054507084) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194347) (lf 7674755358550294872112) (lf 16175194347) (lf 16175194347)) (lf 1106004)))) (node (node (node (node (lf 1335429) (lf 94567060209708) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 123158724870216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 1080987063388209236) (lf 7449731143) (lf 7449731143)) (lf 132507191877809)) (node (node (lf 95117487743109) (lf 1117004865827602439) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 14967005383) (lf 6051252706886319079432) (lf 14967005383) (lf 14967005383)) (lf 3326223)) (node (node (lf 10403111059) (lf 900822184887795736) (lf 10403111059) (lf 10403111059)) (node (lf 1532087) (lf 9150611981338590085174) (lf 1532087) (lf 1532087)) (node (lf 15101321425) (lf 882806691430170636) (lf 15101321425) (lf 15101321425)) (lf 3490125)) (node (node (lf 990879889489084564) (lf 8855355975473992138780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120437257) (lf 1117021358502264896) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 8781587010278994346006) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9060384779))) (node (node (node (lf 2483101701) (lf 1053942377423388726) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 15301640276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 8855473103149164445786) (lf 53331750395977) (lf 53331750395977)) (lf 1859795)) (node (node (lf 385055) (lf 1008926172627337306) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1080958476085788716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245001371) (lf 7453250292487068925960) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 10256524826167014998022) (lf 1080983764853276696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161584323) (lf 8633977048683239768122) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 6125039689778361270292) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 1302683) (lf 8855473069064303984668) (lf 1302683) (lf 1302683)) (node (lf 99740291233317385788735498) (lf 8265123239698251857992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 7231871362397781671968) (lf 7315742821) (lf 7315742821)) (lf 125353386082328))) (node (node (node (lf 1105927) (lf 109960491499584) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 126459138850916) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724066449) (lf 891800695404544032) (lf 114912724066449) (lf 114912724066449)) (lf 1007677)) (node (node (lf 1695903) (lf 1117019160485757030) (lf 1695903) (lf 1695903)) (node (lf 12013838485) (lf 9150666019036560490540) (lf 12013838485) (lf 12013838485)) (node (lf 6241755165) (lf 5534689831825006821388) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 85232590831888008332066826) (lf 128653330300956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 9150666026733141884986) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909249589412) (lf 8191246162823429537812) (lf 125909249589412) (lf 125909249589412)) (lf 3441003)) (node (node (lf 123156108132508) (lf 136350985551916) (lf 123156108132508) (lf 123156108132508)) (node (lf 59928820162629) (lf 8855473093253559795784) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 7674737337554715590692) (lf 15906676941) (lf 15906676941)) (lf 1035913685262712860))) (node (node (node (lf 109960357789828) (lf 1026930672914726923) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 8633895976193365557292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 5903624711100845686792) (lf 1794259) (lf 1794259)) (lf 3514795)) (node (node (lf 11879456909) (lf 14630469656) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 8486421108292781178934) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 6493929530858903093260) (lf 15101321435) (lf 15101321435)) (lf 3408193)) (node (node (lf 1286173) (lf 1026906483658850332) (lf 1286173) (lf 1286173)) (node (lf 12027736546106405347334) (lf 1117004865827602496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071983720075411622) (lf 7305658333195195957270) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375481)) (node (node (lf 15235113123) (lf 128655343566906) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 8855446073854818779212) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 999907981276201030) (lf 132507192058063) (lf 132507192058063)) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p27938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x512040c069010102be04680ae815b0234056407d80d201f2715c08f1c5505de047817682eb023c0ba417b811e05ea72bc04f1cad01ee028807a9c3301b470c4f39854a3bca79bc5df0cd5379e1708de69d8701ac7614e3f8a8a00da350c03d01e21a8471f46df8ee21b7a79ac0f11c7d352e2e8862a836f01ac0db81449a2b178c13e40fb81f6060c0c08cf281f734540c28d4a8097012c07d8e5c8a4b14943354f338bae09fa38dc6fb0e3501e602780788d631e2c3584f31811e07047944f2f836e038a796c1ef04313b961cb8ee49c7b024471e469b80d2013c03e40c58d36031272fc04f1cbd3cae086842501c53ca60868f27884e038a365c6cb01393c961dc8a1c9e471c343414f218d661c3a112c22501893ace1468eb29e3f043478d4f1d8e1e1c663c687189e37024414980e287a3024c1e8469580c2031434a878b0d0601d40038eb69e330adc0714ed5818a3b5409f43d381260f4a78bc06d052a038a36dc6870db53c2e07884171e153c4e207806106723c4a78ac0611e270e641bd4f1181e210742b58f0a8d331a640624f0f8e42112a34cc6990d0e01d234fc69f01893c36030814b027d3c2e1cd867780c219da784c69501893ade75b82208eeb1e4c3ba863c9e0f018401f80709db3052c07782890da53b4e0308041074201ca760c513089d1b4e0308ed30e821b4c10f8011000e3b02769c0610d161aac76c42259da60892782c25b05713b1e00b80c51d8e19ca781c1171de11c5e37d87168d971b2c06246978d2e0312780c2990c451a8635081309dff3be41994efd81fe0ae277dc3611c913b360f78ecc9d5b01b4756423f811208fa378c7930de13b7e04680ff04ee3b7a77cc7830e0119e633c87269def080c1744ef58cce1e043c987908cab191c23e84cf0ca919fe33f87309d5b0a54756473788f2145a37ec7930e6d1bbe377879d0df91e0e3c287828d3b1a74062472b8f261caa5a9c58316a51a0619586810ddd1a86350878d0d093bce21480e29de301ac0e182f302891b5e3c586d68d9f1df43674eef8d821a1e3be86869c7f019471f4eed80c6031476a81409dd71e7437746e5821614a40f146d98db21b941594e3f807a01c2348c78d0d211b8e37182b28ee718f43338e3f0ee53b7e02a80ac8d9b022403281ed1dbe09043668ee98f1a1b62769ced30d9d3b9e0328ede9d9f06a40c180c501361b2e34a878b0d1d19ee38b8679818a19ec34f46718d961b4c33886790d061c5476747118d32031233bc0c50d2a1a6433886770d061c44767cecf00e93b96062837b0d323b8e3be87109dc31b4c3a087149dbf07b41104edd86720e0276dca6d0472280276cc071000a04f2372c78d0dc93b5e049842301c53b4676880c48d4f1df43534ed58d4e3b4e3be86989da31a6c735813c8dd319e43744ecf80120dea351c78b0d453ac6031803f01de052c03880c51d621a0a766c2a100da0bc411646b78ece1ada75ecebd0d953b2e0d7813c9d931e2c36546b38f1a1aca386c78b0e193b1e3c6869682f3023c0bc4ec581960ae2761c11702891aa635487670da13b0609e80711d7f1a8c75ec78b0d053aee3c686a09d6b024475a4e658126399275cc6790da51d763c9875c9d6f1b4c06286790d393ad614e82549d6707b410f42b185621b8e06286e31d631e2c34a4eaf80da0a84756c1ef045901fe034807e9d570bfc32b476f80da0a840f7822e8cfb19f43b7417d811e05f2754c1f903f6191232ac48d0e62195433fc67f0f0d3a9e26c81cb0a2d1bf637e832c9d4b028c2054ea3869e102a750c15703113a2674486ee9d3f07441964e9d854e0caa74dc2c905c93a663a5867f1d2f1c141964e9583ea00da340c6810df91bae3ce86ea9d271454748c72b0f261d1a747c6470ca93a36271866a8eef1ddc31e46bb8d761cb63c2872c8d5f19fc3574e8b8e521cd63ce87349d131e743bf4e8782120ae2742c6451d0700c401985489d0313ac05181d9034139fe0ff829f04a539f614e82509cf70a6c12944798f061e143a4446f88de033c23c4e79803a00cc1b741f383e607c41884e77862239d604881f1053a094a739c4a1093e04a203cc069020a01e2729c3431ca539c6049842b06860f4a737c2b30d961e2c3714e6d8e2639ae3b386a89cd30b2c1714e6781aa036c01b41f583e607d43224e65885a0f4a731c43501c53986273840680030024000839706f239542254e5f82063976034807880f7040c03483b100f5396e08b813683cb139c20541df83ca032c0ef4e598bc619aa72bc069020a01f272ac70d0f161c82729c09308560f32293c5270cd5393e049833d1c9d3946212806f074a0cec1c64e4f87da108c1e64e4d8902120c3218e4905c5392e333832b0f221e4c37f4e49842e083c01b4e478bc63916275866a9c87134432d83b90b82390625986670e6a38fe3ce878e8b4f169c71ec29f04a938ee0fb82508ea71e4c3a94e398cb613442e7826d1c6f199c36f87710f2d38d62f18e3389ce19aa718c65b09a20ee425c4e2f8aea3862716c4cd096938ae09381769c5318fc2bd8577054608b2713c6471c4b193c32a4e239c460c4c18d89789c47260c18b8b2e9c430c6c18e8a9492d7260c18c896a9c3b387470fc5c314d9387610989dc9c3719741638313060938660fb829b0469385e2e384d707c9385615685c904d9) (q (ReplayFast.packedGroup 6 0xda818c5410c89090614381eb04ba0902817c41f0ace0dea816c0e1019e08bc00f807ca03710ac80d502b837e0c3c14e8328a0530c3c73e5027894a0dba161c0ff01610aee16180cd0575409627580ab0349408e23f84c2a04304640ba501f8ba219aa80ec10108e9406e1a1838c86ef1764315436d86da00841bb5019820202c280bc33d06dd40563208560a0271cc43ca5011899a145a807c21305d1403616582e88b47170c3c7875b0b45402e3bd87610b490cfe31f855d0ab6017419f836e85cf0b24173500984960c42803cffb0919401639686f2a00714e42d843c989c60f2426050018d7a1e527ffc16d09853ff629e80369ff71cc43c38e8e9ff31cb42464ff78e8e1d243958ff58f0612343188e8e87cf110c2e383e69fe714f429d80369fe31d6c3c74fef891a122c095834f034a102c0e384390a353fb6270866a9e330ad478c4fcf899e3f3a7f5c6030c02038c7f3846d0a553fa630180e29df33be41964fe783b2075c0714fe5838e14aa7f1c2a50c1d3f8612585b29fbf199c3168e8e9fbb14e42ae4fdb83e2094a7ecc7830ebd3f5e18d818b839a062a7eac7391fa71e0c7474fd18a6216927e7c47d09713f3603287151dc63ae4388800d04413f2e04680fd01c53f2627184c69f8f015c05741e587a20f4c19e81e49f8b0ce41cd8fc386f63c8e7918074837706ec0858f269f83018c3c88e6d02813efe02080f1074201d27dec53f0b61027607583dd008a02727ddc4e903493ee6020839506f63ede79180729f6b13842738177003a02ba7d9c11f036d3ec623f84c0837b06f408f81749f5f178c2044fad824a0b2c0ba4fab837a05127d4c47f09c213f42604f598ba63d627d3c17502f2049c260469b84ba07ac34d4fa58372078a7d1c5230cd53e8605581a09f3f151c71f4f9d8ade19127cdc5490c893e6604681a29f2f0ecc0404f95868e0d143224ebd9d7a088227cc73f09f13e4e1a0836e9f2310941c64f8f8ece1ce42594f8d8c0219ba770cee104453e2e16482e29f1301ac0e180e29f0f17542db4f85920e3e0e2ea8e449f03181c3374eb7820a3ada7bfc01d1cb93df629c855a9ef717442dac5f70b693de61fd866a9e5f01ac7974f778c4219aa7bac4af02c13dce0cd866a9ee307141944f6f8bb619aa7b6c5dd05013dae14b81c51e513da62ed8e449cc707147314f67826e046c1714f658a7e16da7b1c33506f13ce60e1806b1e713d861a083729ebf088400a837a9ebb0be43224f5b851215a430a85ec9cc70a947314f598a7216da770cee106fd3bbe77781d29eaf0ec403f4f5585b6191213cc2790cd53d4e080819b07f602ba098c04702613d3e3a6869f0d061c5c7a74f5183ea08627a7c0751e9b00241bc4e6f851215a430a8e6f04413c3e3a68f0e8c7b1be431e4f4b85960c427a4c68700e93d1e219833b07193d161948f43854a19ba76ec2f31db93d0619a837a9d87070c7614f3f8e0e199a79ec2a51e7710cc07146d988ba18aa34dc2870db209021d5c3ab0d353cae2ef8e449d970a94071468f8d463b2a0aec11503521a4c34786a70d6204f40ae82ed1e2b0c0c1944f118db601c2786c6671e171c1c196434186820cfc3224f0980e23afc7654edd9de204841888ed986520a94767c5010cdd3b060818eb7809a3972758c7950e961452716c10b08e1388638f87949c2f0d442454e1582963b2a365c0850d9525ae0328eb6844b0194112479d81d23b3a3cdc08b1e151e661448f108ce3019c338479783563ac2000c41100011e4e2098ec08f23106476e478d80de3caa3c5c1ab1e191e160d58ed88efb104478a46cd851a1b3203ac06100e901c6030807080e70184039407780c201da2d1c6590b45169632c85a48b4319642d0459f8cb2167a25bc65b096d12ce32d84b28aa319242a8415d810e057210fc065043d0276042809c84830224120415f810e057a0b0c08702c10df6033837c86f7019c1bd4099810a02621ddc08b07750de603383788703019c1c0437f80ce0dfa111c0650445089e032822684430194110414180c6050209fc063027d04f6031813c877b022c1de409b810a026a3bbc4431c2d12463258490891f192c247448d8c961232121c08904850efe04583be860b197418244b98cb612e225ac65b09691dc632d8e2c8613197418443078cba0c1a245c64b09151dae710896a8ed30c6470a47678f0a1dda3aac7850ea91d963c98790802f1df400b474d8f163c22384c78b0ec91c1e38487068df31c2437c46e18e121b8235fc7090d7d1d2e3a6874a8e7b1d3439e47318e9a1cc238fc74d0e3d1af63a686bc8ec31dc43b0471d8ee21c723adc79d0eb51bee37d876a8e871bec3a147278df61c9a3a0c7410ed11d663a087588d931d04364473f8ece1cfa361c7670d8519ce3c686728e171e3438546c78f1a1b1a333c79b0ccd1e563cc86668f231e44333478f8f1e199a3bdc7970ccd1de63ca86668c7b1dec31e46758ef218f200bc675002d19ce33980169d6701947594ecb822a018c7654e7f812239fa73dc0911cf539f60488e7c879b024c1e640b1811a02c2717c06d1c5d08b6036822c879f024c1e7423580da08d2118c06d046108be036822e846701b4119425981220962128c09104a1094e048825284ab024412a4e3b812238ea12bc09104ad169e04885a6871b01bc1c6414580d6) (ReplayFast.packedGroup 6 0x3b3c15285e70c9e18cc3168647210e1f8c5898a8121fe2c0c2738329037e06e4575891911363e844b7489b82ae072437783068fc734d437a8ecf0bce191c3f184e709d222d44c147e3864e18cc323862d0dea421c69a8ecf0bce140432687e3019e10a4305842f0a562b6461f90ff03b6302c05585e31cc11f8e31986470c5a1bd48438d351d9e179c3f18831119243fc72c889c8fc7140476782a51a6a1664193860f1d4618cc323862d0dea421c18185e70fc6260c44d88c70a563f9c45a48c79d9e0a9432385e71136260c4d888b49137226c87f88c69363038c7f38101127d260e60b90ff17dd24fe0d08fbb023205f245ac6471d9e179c49f864d0c9e18cc31889b1025a22d42469005130524fe49f90ff127122d632388b5039240e24d8c9b121fe267a45ac6310c5a1cac3b2848d0b8204b44cf47e386062afc23180e30032009445a8867105e231c0be8e470a5204dc3f187c902ae07246994abf8c6218b42958f891cc2100c2dd85e3069e1e548668abe9f133f2c07e882f1c8e076a751c3d31ce215042408f5d094534d637a83031d9e0a9428086330c6218b432384e1212a408c7d48155037e10bc18386f30df21bc439686670dfe16ec7c490870b820ca469a852b038e0cb44338b87152a2df4071848b014a3a8a7c4cecf0c9a3e247f25109964218145914fe5973218145ce4f8989c2140481181bf1f123b6237acecf0a02193432786330c5e19842659103095e408c0aa83070dea1bc43b086ff21f243ec7c4cd351fca0cb269acd3508fe14048118ecf1f5210bc25281bf054a3e2425190f100de0d0c30280e308c60f3a7c4cecf085e0a9417c8f8908c6441e3229105885e16a41a583cea2070a9488184d1099e134c5f78b0b116e22d461489ab064e182c7f390f308c6038a881c2a5162630fc4638c1711920c9c30584dd09b6038c4d88bf708c644067f390f2a1ff18b431783b90b8243f63bd87610b3d2e3e3b0873a9307260c2808b8f15d61384811831f02aa0c1c59749839d9e0a944338b9910d22bac3058605064e0c7c0718b9d165e0c14183823902aa055c54a8983014213a47f381a0a1f343e476782a50bce219c5cc886915d6182c3028327063e038c5ce8b2f0b3e16841dc83b704722df454a84e708c602942f18406a1f33b3c2f38b99171e18147d490f9173943ee76785e716422c4c3028fa9164643e61db859ea1ef17f433750f5809a01fa879c4e90a5543c623f84c12036128a877c1b92081122631b84890aa143b633481a1033e014c05850eb8a6e156a874c71f0ead405e2ae855b00ba405a873c77b0e3a0faa710c4d71c421dda872c5e90a66167a871c5e3015609fa870c36106d200da7b2c09301223d92405c5871015236685588d89d7b3af403a50df8cb216d442950dd8c8e136485a50db8ca214cc3b950d98aba190417150d782561232857c5c1215d435629786490ee5340686a8d0507ae340286ac3d907ba3652869c4431d6143461a89090a19f410c28b4d33825a34ca859c4e72165102604980911eb20234017801b0baa10222dac5d10b6919d633a90cd8e62122a865c4db216943262ec866aa18f0d5c24548978b9e225a862c5831185430e29f86050b71430632390b4a17f024c047847b08fa131c41350b38bb642ca204c409080e116c1b94829812602442e585c110523d644164e258c8e389285ec4df09a62242855c08d0122178485550bb8cd209fa85cc4e11a6942de4028583101542d67e98778a167024c0468461080d350611c8d109a6b024c04784ff098934460488d351a22060c0c28d409a2334d4046809119d206046884ff589aa191c3ca87790e623fd2712cef51c49225e04980910b86173444b50b188fa1232857c53104720ee42d24da18cd2068269ac08d0122023c6848da1030e34d2856c27f01a6031c1604fc5882e3f12855c213050142a629985c30472429e7f885a0a14b1dec33e861a912f22647ac8896a147024c047908e8b6b024c04885b4a1431904174509fa13e238c2e4882ca13f16f42e18830a13b163440a509b8cba421a84cc7310f0e389a84bc477080d4256049808f08fe131a849c47d1ff33fe43bc5091a026122a847c47f0a0a1322846c29b03ee08ba845c2952101422651f8a2b06a6286a843c5c304721e3c775830483fb07f40ff8644a10b19140ff8310a1070224143869ca10307bc1174f1d882e0ce41c08f1d077d41fe20d83390ada0e0283ec1151da941ee1e783d320f3138c8115077811610643a6420583d2081283ac1bf061e05d2839c10920e306e4071506f852609c4836c1f104a141ae0198136a0d3133c725506786320cb2832c47f1ffd418e2988550912b01747b0487da082038c047831090df21f44378355112921f61ab835110f941861ec83d719dd415682a8300a0bf191c82ece2706323bd282dc319055a392a82cc72d0ebd3ede7db8378a0af16e42ea83cca0ab06e425381e2a0a710cc3375051821603f467a504f88220e64791cf2306fd0d1e24c83470cde15bc1c6504b85da0b2c825469b8b3a1a6a826c5750469412e0dc83291db203340f150498b3a0eea823c2970651411614b82b8a0871d2c3ca504181220a74071503f854208b281ec113022a338281dc12502f940e637f832c9dab018c76a46db8db608fa81bc261206b07b411f503380ba))) (q (q (ReplayFast.packedGroup 6 0xe5c1c98de1199d365e6ff8fe49abf1474467838f00de01a4014801919ae0e746f08cca9917133c858451d874232b486688cf1b2e147c1c7806f0052006428e8de11bf237f228ec8cf195a43346cb851f0a42374c28e8c8b01de0e3c037806b004a006409b82e102fe19ac6ff8ddd073236446af8dda9bbb03bc0358d951bba357e0d58d5e9bff00a400c83730bbe0dba6e9c38f00de00a400c8de11b9e0e646e84d97871e00a400c8d971bfe0e646f08e090a52374a6ffc06f005200647028de186e60dbc2ef8fe49b2f322c037806b004a0064077839b1bfe366c0d5813705c205fc6af8de09ae700a400c83731e6e0dba6afceef1e0d322e1c78029004a0064645837306de3cac09b4c8b80de01ac64583991c0a36442908d729917322c7048d950a42052c6e84c8b8a3e14a46cb814b1ba5234e1c98cc4919f01bc0348c8b190e233c1d18d5c919f322c866806f1abe0e3c06d80c90a3e04bc46984770b1630a44674c8b8736322c253812e991701a46458069210e147c7dc8c8891af235c46f50cd8a2232b2843c38f09593f0e2f3806f00da159c7e14cd38726334a83ec7410be140e629b855ca02b15ac40348d78b16164446b4fe5804a006472281369f970e4c667479d810e1e727e1c57d100d369606b80c903c5342e0d58cde830b342c6d281851a25342e0c381811a1535ce0a58dce9a6b01bc0358d6f1a6705246a44d318d8e0822656c38f025e12b264dc5e30156102a637c0290032176c2ec837098db036c0148518910706bc83e487981ae0094722817690bb21746378185193521760c3818118d914662ed85d1079d04be28c80d7019201bc036806b0f52078c2548d3510f234c44398fa109aa1d1c395885d01e635cc2828877216205240978d6f1ace15ac827485d9a6221e442e80d70192078c037806d00d232b46508ca90ad634cc4414fb980de01a41cb8c869f43135428b4e919d2212427c4c015000e3f0a7abc06f00d601a41cb8c969a6b035c06481e31a6a0e8c0378069072e32a27a4c5d90ab53a8e0378ea307320e7c6ab4ea380de01a46438391190934be03580691a5d37e61cc839f1bf1385e341870d06f1375e2f0866a843b3c1c341821d0e99351619a8fb8995b035c064806903a2078c6564d2f8d5234bc641806b00d2324e0a38c929a5f01ac354806919491aa6354814b029a34ba354cd45029235aa113c2270d5205023efce450fbd373664c81471911363e06d80c908ee176c2384d7380de35cc0a58dd707361fc26b9c06f00d6366c6b9839b1a6134d63ff81d10fd934ce336857c9a6321e43d781d110b930fe0a5814d1a6130a6037806d16b317f42be4519895214623a7c3f50cd5146606b80c903c601bc03487a90ffe1fc43f681d10a321d3c3838b5919560e6c6ea4b598ffe1fb43d481d10192036c23b84710bb639143e6831b06592d3e13882b8969713943354b2180de01ac0348d8f198e052c6e64aeb8bc2084c571d01505c52afe036806b05920bf24dfc5e10ac526c6037806d130714dc2bd49798d121c4c1cc8379001201ca490c5ad0b5e15da471c28912d52386338822091bb18fc321820091b70a4411048c788923d2439148b580a23d5a44ec4330719226e06f80cf03c50fce1f9833d07992156754822c908712c40b04841835e04540a047e380c606cc34e46f589020d2c32246cd80b60dd2157c08b0b3a07b44b582210d9a1b5415786fb0bd918be326864f0c62191c7678501054a1bd43f1862f16b2215c42a8ae3165e2d2c3058605064e038c5ad84a5168221044218b4708c614ac0e38fe712f2248426e889a908718c431684db0b824342420c85710aa038c59783191c462a347f380a10a560b2449f846308fe441c7d4462f8c8e193c3268ecf0dea14043f182a5063e0c8c5908843108244245758b0b094a182c3028af701c618bc18c831b150225bc05090651fce06940d08b130a5619ac8158463021a178458183d104f60db41a883b905c237ea317cecf054a193c18f8843064621043268b210c16038c32386f50a021f8c44e896f20ca3f9c881852b0c5e118c581489d8c8e193c3268ecf0dea14043f1831f16160a94421832310822c8430580e315d618c426e862f1606118c29581c71232226e096832d091a1cb4380462f9d9e44242f3862d0c5e170487f878f0eb643ea3f1c5e70996139c27484e10fc60c7c884896f15d62c0c589831b21fd1f8e2f38b59168e2d3c711860521fe2d6a37ac3030dea1f8c2748e228fc71bd418983150fc6396454a47e38dea0c4c5be864f0dea0c4c5c386650cc61934318862f21f21d7c39684a51c2e2dba37ac3031d9e0a94280864d0c9e34d43f19109064e227446e88db18aa181c37a889b137d1bd676782a50c9a227446e864f0fc6442419388db18aa181c0718d35187e1bd428086330c6218b43238157060e1bcc37b86f90e5a1cf433384b90b760edc4708c29116a231c60548e18c9a18c42738c29116a302a44ec64f0c9a3b3c3f19109064e34d437a83030c6618c431686470c161814621889d1386055c18386f30dee1be4396873d0cce12e447084e7185a22d460648e1876e16ec76782a511c2238c07185010c6230b445a8c0d118f118c2958fcb1cc122d61ed848a913b3b3c152860b0c0a23844718501113713a47f389b10a551f8e69a86f50606) (ReplayFast.packedGroup 6 0xffc1b74043871e0114021804702620264037806d02ba05240898da50a420e8c6f18df31c223cd40d986830d4604fa0aec06f00d605720ccc2ad06320cca098c0db01ae03246cb852903ba026e7228470813302641c7806f1b2e026c074c3a11ab9026e06c80c90052006463782bf0bc617841b840998a4a3692023c043008a01bc023809b1b920264098806f071e036c06483a31baa03a4238413180de04c204cc06f007a344c07381d303321a4c04c825b01b2032415c419980de344c073812b1a6a00f40cc41d380de344c0958d35007a05fc0c2802501ae05d418180d9019201bc83a8dc51e0a01b40378dc103da0a340738f11047d0666343807081370114037804700da370409580431a6a035c0128f3505121a0c36b809b02fe0664689818520ea05d46e28303206d06660228043008e01bc04d817f01920064057813187460e846ea83f91b9d026e037806b1ade044c0958d3500da1a846e04047808e026c098415d87463662098c043008a0534037806d00d604c46f18d991be6057479a409b8262026c0238043008a04ac037838f01b203240148019057240941d0836f1c05026e04d8043008a05343d2415d82261a0c351878a8137011c0218045029a03bc06b80c900de01b4012801902fe061c0c081311bc6349c6d980ad02ea096c181809b1dbe09cc6ef8deb1e0e07a414686da8137009406b8175060601bc0368de31be6026c79a86830dae41d481a8dea82630e8c021409b80de0094144828d20ea379202fc05f0fb5011e0218045029a00f41c780db01ae03240378025008e11c46c783d5026219ac27584e307ea05dc0c283a101b2035c037806b1a4a36446d8815d013504c606d80c9071e363c7bc8470808f011c1c780e98a460aba023c043008a05340958fbb0f4a035c0bf802500de01140218047030a05dc2708187071e19ac1fb83a11a49011e0bf80c9003202bc273838f055d010e0378069008a0e3c0358c97022606646548147035604fc35386c10086011c66b8523026203a415e41318a461444034806f00d6325c0d5814703a6061c15e40478a2201a4037806b192e06ac0898147027e1a9c36080d70192006407b81d302fe061c0c08c79193a02bc0568fb51cb1010e034806f00d6325c0228199195206ac0898147027e1a9c36086ab0dd21a941c7804319ae03dc02f81d302fe061c0238c7880bf144c656404781ee01a4037806b192e06ac0898147027e1aac3748e6b00da32dc064805f003202b412d8047197a18841398445087a330c3d082890189011e07b806900de01ac64b81ab0226051c09f86a70d821a94774806d196e035c0128089051a07b476a823f08760c0c0e9817503023272021c06900de32a406d80c908e211dc30881310ce6010c0238c7907f2332a339c3d50d2201a4037806b192e044c0368cb700be026c63c83f919960fc43108cd5197a0cdc339462181920064056825b00da01bc0348cb704e6330c14480f50565026e0c3809a82630f5475d869100d201bc0358c971952051c089817f0c4231e41fc8131199519ce04481ed0ce51886021809b81d2026a0cccda50a521884274838f0331188606b80c903b51476014801919a106666b98620808b0e3c06d80c900de01a428e86791aae011436584711b1e06647f28c8683330e3c6c780db019211dc036806b00d210741c98c85196a32540cc81b3194e234c660861f1f86334a469c56b051203d47e68381001e005447146cb8cf2355c310c06f00d20fbe7518621199501166ab867900de01a402283ef199632a42948621873a335a1f7c0690726329c2948ea2808b355c33c806f00d201144698cc6808b37746ab86790a3a01bc0348c8911ae332c0378069071e0e7466b8045057b31e4157cc7d0cd50116034806f073a335c0d6838f01d2011433580d900de01a401382bd0c4217442ee861d18da330c1298cdb19aa0a2465e84210ad20aba15ec0db01b20324037806900be009c23983d50bc617541f7825319aa32f420c828d0d96098415e8cc298fb036c06483fd18fa11ca46bc6791aae01a446b83931909235e6ee86790a3a13bc170856b094e38242af88d71ddf01bc036857a9913009400c852309d204dc6444ee780d601a464a839119313a8e1cb8fca911b0e3c4464c8980d23a8c6444df980d601a46f0c393192937766ab867900de01b40348cb7072632d26abc3a11aad365e2948d8e9aaf0e6c33c806f1aae35761d18e029aaf01bc33c839b1aae01ac6c8838f1aba363c3d4814b0332373a6aec06f0cf20e6c0358d910a52373c0a587a88f93162c2c985910f861f243df85d921d506660cc866a8cf319e41c7802900320dba33cc38f1b2e19e227cc4f90e2519e633c8d5d071e0e6c0348df9191119e61cb8d5c889b19e42264d5d80de01a46ee8de11aba0e8c6434de1871e00a400c8de09c1301bc0358e058c7e128a6eec38f1c0a148c6ee4e05871e036c06484711bf30fd46eec3f70cd5376e32184a28333035c064819903b9374e07882891abf1d3476a8683000a01c266ec1ed12d533661468ee687ef036c06483f718de11ca668c4e706dd31f600c9019119f1774335451d995a233c1c7806f00d200a400c851d18fa147c66c83931bc2334263ec8cf0a3a374c6af48ab99ba0f7463e488d90de22341a988aa9ba70e3c03480290032)) (q (ReplayFast.packedGroup 6 0x16f456f50e9a1d217042e18ab8a1d32b742e78c0ea007156c80185629bc7177c6f150378cb640da872c6ff06653bd662b85c915b9313e6278c0d0b9e2b6a627c5c70b922ad2568cc4f0b9217145684c4f989e173456d4e59989e2b6c72c85cd1de9437e0a284a299a7136466950dda1ba13442668c00a1bb30dc26b8bf8a1a30c6480550cd86220a7412950918b22281239bc7371d1d421e87b8bcc934b10bc31446ed8bb2188a177c6ed05de086c2be49a39346133426989a49347304c26c89a2a0e7392c1538628a0cb0a9c313506389d205dc18849af89ba26ba752c4eb1d4941661ab835517553cd679a83d0a0af172c827c3571ffd26be26784d5135d413602e8372a087055411b8310a06f11f47ff5035863242d2637c3190f292fce26784db09aa2fca602c669180a31bc7a9c42f0cdd1d8e11b8dfe87d33d4c3ab426b86ae136c3af87630eaa1c7c3d0826b07d1404e2e190dc9ffb158c2ae836b1ff93c06780862aa017074421d50038c8239da7ffc64b21213fbe230852a9fcb11843114fdd88ba188a0c5c1cd031609841974fd98bce43f27e8c3e921d215427e5c3570b82192c3ca8779198e1c7c3aa83e904ca1e82558c5bf15613cd607080cf1e693f0e3aa87a09f830a9c21c862a9807300c2e685cb1569300e56885cf18052ac62e185c115613cd615c8f349c6f38dc137499b812e1e5438f83e89333266c7e0899909ae26927e0c4d909be2fa24cdc4db09aa13744cd4fb980aa02ba7dac9ad09be2fc27d5c1cd1e193de6153827c9eaf1afc38381cd06360c440aa818b065e0254153827e9ea71cc424847db8fb60bba79ac423085e189a788c423079d3c1604a82829b9317046e44effa0261242773c34308560f3a75dc155096d3a8e32c85310b7e43f2750c58b14bd3a2e014888a9cff0a4c12c41d383a60cca73dc10700f939667138b2288bf117c0714e3b890200da708ceff1d1d37fe2df8fd09bf313ac3c087870e561d2c7f74deb86960cf42ad485d8c9a217465a4de386ca43aa6f0c10b08ed377e82c848c9bbb1bd41e9418d839a06326e4c5331a69371608682c09b6700dc16c8db1890619126d2c47d1f9e3a2c2454d978906050c25147458e6a1d126c8c12d0ca9363e79f832e88f311e428d4d738ece1d7c2d24d5d80ba102a6abcef91c4d34d632c900a9a4b073421d4d138b7a314a66dc2930581335e14f862899ab00a44394cd3839a0622668c29f0c49332e0fb829b04b1331e32c85bf0a62402a661cc570b8a3142463c0f3118d24fe274893e92f303cc4bc4cc181e6413a65ec1b31f811e862df87a08a3b0c5c28e40478bae011a421c1b11085081601f820499730a5c83946d98bb61b623c9c0f70f251e46033879098d713946354c9b89d6326a204c4e7081132de2df9062996b16f48724cad8546413264ec4e520c9326608f8faa992f17647ee4c8d8ba6400a414c5cf1051322632e90de990f014c7a94c7d8b5639fa63cc29b1c7531be1e883cf006a0d247ff825698db15b43db4c6b82da1312602c66902da130c321831091c3110c28a48db893215da46bc1ef0459234e1a783b490f30a54119485d9fb23a3a3efc5390ba615723edc63b09151f2682b85b28f7f03c43db47bb8c860bf21bec33506f91ede7c488e08f67141481147a58e5612323d0c35720c51b6e36d87a10b8e171460147a18db6313c2e58c0c8db716f42e085bf180919e62c786788d9714dc2bb46c19452161c51146a1862209c473b4693944219e62c98a648ce70d5c1aa8a188c4316042c7858d17c114960f882188a3b134c750443d8a8600da1cac1f71cf50af6024839d0a9e0d72098c11f1de1044e2ea8545078e16c2056c2b90bba0b0204cc10903b6078c15c82c100bf13a44674047849609f2022c0570159010e2b688da805301ac034804700860e3c014839b191a04c41ca402980860e6c04c804700860e3c06d80c900520064022847106de0af2022c045008e01ac034811318d6061c0e38099008604ac1c783f700be32646c7866b07ea37821fbc4eb0349044e034804700d6010c08983971931044e034806b071e044c6f0409980860e6c04c804700863e8c1c783f71bf102660358069008e02641cacf5719310af60358ee7072a0e646ca4047813201140218047087a051c1c780691d4604c415e443d808e010c1c7843d095a04bc28e84ef1c1114761c780691d463bbc6c787c30ab616143df443d887a129c3e5443d808e1f22139c5df1c650576267847d0915011e0ae8043008a011c1398149071e00a400c837306de37fc4d8806d00d210f42b58cb90262328221ec8af025a1f7a139c273008e05741a7806f00d61ecc25387bb025e135427784a308f6122c39587470a3509ce1c7834f005200643e58373095a1ecc310851d0879011e1c785250a2212b42928511008a051c0e3838f00de01ac0148019025e13bc251836f1bfe11fc43c866b008e02641394525808a051c3dd84a7008a051c3dd838f005200643e583730a4a188632689b10f8514961c78045028e1f2c3d9802900320dcc28e834f087b3a3c3c0872b00de01ac28089b1094643c423d87b7099e122a21dd0430a350af61c98ca6855f0bb48154273825601a442e819d0f49074e3a5870482bb0e5c021411387ee036c06483f908e2147433540998736010a023c0290032) (ReplayFast.packedGroup 6 0x2f9c12f8a07139e0c641659151222e176440d42d78596219c0b4911705ae453a40dc64b0f1e40dc39a834f0ee2156c2778e09224d097e3af8be704be1d7c165911722a2219c0aa888722621ce43c18be711160b5c419831f1c4e206a445d1310e721e0c1f28aa91c4e0c7c5864887a2621cec3b083b90bb236941a7855b0a5a449c2cf881f025d219e2ec912c84bf0ee432586590596454488b85d9219244548968155032e3694898834f0e761cf42ad87610f2a14b489385a50192036412f82670572347242ec53711b5207e2f387ad89de19ba3afc7ad14b21eb451e87ad14922f9c3af87ad1866207c62789d51866191c89f8efb141920fe2408e48903f191c1658c4f17fe2b345c983190f1e1cd48988155063e39dc58b82e90c9e04ac32a47ad8ebe313c3d68a43149e276c509865b0c8e0b2c8a8911717ce0c6482e8795063e20fc398912722b51eb63af8c4f17ce196443387ad1476191c40f8aad16ea417418f8afa903f274c2218a0b121a23fa3d6c8670ebe313c5f387ad1456274450484430cb2191c85285e70bd2164c52082d914351eb6433875f17ce21744e7831f0596454488b87ad103e29cc8938e270cfe456a3d6c4430ca60b2c44382cb22a2445c18087ad224e222a443c65303a20c0428d82e502563fda42ec75f189e217432c8a070c8e2f9c82e831f13c521763af886717ce313c42e88f717ce313c1f2875f0cb2191c5f0905d063e278242ec3b910ba110c32c86530c8e0b2c88b90d117be28443f6853722b9219e3af88670596445c8a8882f224e194c32291131c99219e3af86590ca60b2c8a89117110e219c893831f05960c04445ce4d0c89221e3238c4f17ce417418f89ee8ebf1d7c4458a59110e2922445cc33189e2f9c6268acf18422e54325905a910f30cc6278be7222a0aec52d888b15762fa44438b80911728bc4ea83b9189e296c15d913f121e222c1c7844108de37da487c64b1df5222e2548b668ebf1d7c52786590ebe28ec516864b17ce313c528888b124e416c488488b93a62f9c6278a5108862434505475f97ce1d7c445490d8c964342445ca6d1486222c2218a349117192c32d8c4f1116244c82d89289117313c4ed864b0cb64344509475f91161d7c4e84887921a0ee418c8c651c951d7e445875f148e445415d84a9121a11bc4438a2a921b0ab4504488b989e2f9c777888b122a243c1f284a91219222e777875f17ce2494445893b12562f861dc864b0cb60b2c8a89117189e0c64710878f069e1cd48869131224e443a445c75f1dde24945f3846f1472192c32d82cb22a2445c62783e508862dc444590a5055a449c2f385e90576221c5f08e530aed24965f3911509520aec627846f11f60f9444382ad12493bbe3af82cb22a2445c5f38eef22122a5c55c883303a2110c893851b0e8e1cac8ad5109989e28e4325865b0886434450b4eef989e2f9c77789cf07ca12a44e64eef989e2f9c254864b0cb62f7c50c8a07088a43425efc64b0cb60f9422190d11409221e1dc84431bed1d7e5f38a4514e2313c3af8ab707ca12a4553475f89521d7c1659151222e447c0b48eee8ebf0b2c325865b189e2f7c3af85e70cde13bc443877102aa447a443c73d0dfa1e543a383190a2a45345be475f8a66192c32d8c4f110e1d7c3bc859f06320ee45be48878596454488b872d191604ac174820f110e449c8ac9108910f00a44434bdf98160f945ef515d870e19142bd8e4d05e20c028adc64508f6120c240848d1c9204ac17450a5855a0c648524efb8632392a16bc2cb222e454489385d905ae3d242ae81691df545662408644a2a7108c1e84eef8a6e3bbc322848122a5455e17f8e9aa2ab1cd425a515386de39242af5151826a085c174514fa19217640ca833f05d2191429d8e489d270d4421f8e9302b94536221843f16dd452e07e8057034545261dc8e31096e18dc277859f0bce19ba88fd11f219a39dc00f803506de157a8a3c3690abd44fe1568a0ca00710b41e742d98a6e44fa16bc5d9225a400c16b82d921c1451630084570c45450e151822ca28314dc2af513f870e15da89ec5d9207144ee2ec8562a2730e1c2bd4ebb89de3aea5f3cbf317cd0f9623e83b906a210fc1f2848a961b11f453a8a7f06a210fc1dc8b0d07cb0f9438e872ea26f193c899513589de43da899cffb02b92aae55585cf0b822af2555cbed0b862aaa3b8c47d0ee103f60cf81a301fa02c2898c47d1c6144be00f803506dd30ce32d865918652f9e89784d7099a2f9a897cbe909a2304a896d11f1cee1572895c5370c892ff65d184d717652b2e56585c10b862aba565cbfd0b9e2b2a894ca410b16286a893c53d0a764422892c50519392c360ae848b09aa2c32891c65b0cb23052890c64f0c9a2c1a88fc6410a7a433288ec4d5099e30da84bc08d0126031c06a90968f5f00a43d7511b89aa12426d2c4cf1b4944662668c18a22f023c01690cc9d4b042c752511587a23d4e2168f52a2270c7c18051118a6617a42d0510d80d201bc06480db2219443e2af81551ced443623a83b4a21743fc0dc819ea213441c01b81692199441e16b82d9006d3e660478f98a207078c0d050ff833e068c07e81e2a1fb196c32c8c449fbf1e247ef50fb8526094a87cc78f0e6a38c2869c4d721a53bd619e83ce989f313c2e085c30b7a2ada56fcef50b86)))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c23e848d02560ba473b815522622bf47b4905b16390d6e12f8a0e85df086c12f886714c9086e10d89d506b60bbc10d91251866283452c83190b9a19242c684b51ed22f9c5248ac1145d12d661a84cf155d10de3248e4a86b7086c5ff8c1715760bbc8928c3305962e04892835b17ce3da42c68c1e86b70c8419188a70c92160c82d8c1d183e43dc2fe85910a1a41cc40d8bb285df086c4338c21224a219c5ca8c4b0b7e44745678c330c92304c82d8f691899086e10d82ee84cf17f487b86251ed6188a10dc25f04ce449418f84370b1a086c5628a7f15b6389c7b48781156a1cac5f0421b863e163416584d50b06164410d876306b62adc53b8ab30c9e17f487b8fd30dfa13bc39c81550ee10d6e18f832106460b2c88b8f69105e2a0456c8aa70c9e389c1c384511fa61e0425b87390e5605547e7877102ba0edc277834f06b5086e2c88583224a29e45638ac3153a193c7138f690bfa0e1c3c0877f155a15f439586eb06ae086c3ed4437863e135489286490b9a163421b84b506321d7432d903720ba39641ab8f6916011d762e686491622310c713905d1ed21e0431a8bf50e56431a25acb8d173a2ba47b4864f16f60d5c89944378b1a173418f82cb09aa44943248659086e0c643af905d0e621cf42c186df0e3e11f4246812b05d239dc0aa84b509de27bc7b490f715fd1c7e5898f6915f51b7e1ab88db170a124221bc58d063e0b2c892858314161d8c21b86df0dfa055450a8f6921ee2b94277864f1faa1dc237ec2cb15520c4431f83950af11b7e5cc8f6916f110de165912514161d8c21b8b7d0bfa2de221bcf6914290fae1658e7706220ba411b812b16190d6e492860b086d099e433826713bd09be286866e84cf219c53785cd224a43f426a86490a621bf413383190ebe1d943bc878f0ef61c7c39e86ff0eaa1d6c36f8e4b20ce1d7415382a903a234d457385e7083629c47b486290cde10e4277826f0a9e09a41f5893a84df173426a88db196e09bc135889f06b61e743b8475d8c92173426a83191c96097446d8a711ed228e2135cc471ed22fe2133c5310b9a2e445d08f6916fe0ee41ab8ac104d6169413182668dfb173489290fd09aa192482d8a16896f0b2c55483110c7e0e542bd42ef986e44941778be71ed2163453942ef986e0c7c4e889e5148619248928c172246193c85a864f224a0b2c51d83190eba11ec31d8aa902aa16445c38b631ed2160c5b98b83077243dc2fe838709de0bbc37e84b68ebb0c64327875d02aa2e1c7b48b731faa38c23aec3190a620b2c60b8311046e389c3c0875d0b4a0ee45b98f69170d30de4338a469847160c52b48db8c92196446d4c178b9a16fc55e4c13989630dc5678b9518020c645604be986323cfc8334b878b1a2e1a5c9c3011cd122f61ab83551759219e43388bd1717097c52a486790ce22f452c4acb8772244a560c6591725219e5608acb059622f4433426784ce3f425bbc3870af92b062758f6f117a296c2c784a9143d2abe82d8a5a90cf2f9c5f4886715821d8c55748678b7e2ddc18c8a4910ce28ba5bbcb8b0ec62dda5f4cbe70b7e304c5ff886717d10fde05483f69807133c5244acb82da2b2a5ffcabb06322e025f0c35702b92f7e1aa8ffe97270ee47e54b8582563bda5bac0591e592c366ef8ae695a32b442de85c30b7e2b4a573c5310b412b2e23f82cb155342148664a7389aa133460b48bda24a22f2493c355206d22f649384a9117a39142ed85bb04be29cc5548aca959b196c32c8c429597294453184d513ba0c6481b8355144d2aa653988bd1c8a249c25485bb04be13543258aa913ae416c558c65b0cb230e2554c4d50c9629ec82d865b0cb2163c5e24a7b8b1e2732539c4a9117a39142ed825f148a28fc2c78a1a924f22f472285db04be12a44938a1493b716045b54927924e283a494c1030349249e2c78a04924b059404784eb08a2249443e43c38a120f0c26249258146100a22fc42f1bb91146228845e92273f3c5c7859e922301bc79d48db9f861de245ec8bd11b6449452748db917a236c8928a3a921f05b488548db8cb222f412f84a91116135446d9125145a287421f88ff121a274a46dc8bd224a282a45ec25f095222f446d8c230c92097c25488bd11b6133432d888b146a2e1455e8319144a10fc805890691b7222c53084cd20b240dc509831913b522f6254825f117a28fc46d825f095222f426682cb11162824433831913a1219e32483b90cb61e3c663904310cd236e12f84a9145622f626682cb111622f41f28a210ec70ee41ab815d1b4a1cbc0aa87610ec60c4245ec4cd143228c41aa9037140e0c644e7489386ae40da445cab11805221e31580790769219e39a875b229121561518854903711ac43e480d89b628ba12fd12504bd1d7e32c85c318dd097e795825e85af037c238425f84be296412f8a3d0ebe0b2c43390c9032a0ba412f8c3302d2454488b8be705ae22f440d42d785964324433819505d205a40aa82d7101a2abc56791310e721e0c713831f14f5203656582cb22a2445c40688931037449c8ac8e48901b192c89887390e7a1e0c3ca8319172a389c18f8ae685af2b2c165886702aa454488b888711260b5a12fc75f04be203416b425f8ebe097c3fb82d684bf097c2e087fb8b86273a12fc75f04be1fec16b425f8cb20b2c3af886702aa) (ReplayFast.packedGroup 6 0x171c51a4df78b7a170451b424d849a091410d469980c21a626efcb011cf90af61eb82bc9ba7041c03481c51e4d369620b833906f134b612a825103fe16c268ec14d029634b2669c5390b65331e74e8626996f17dc3124c9d8bee16ca649c0f100e932463448072989714fc6254c838b8e3882487c4e5121d238626b88e08e6f135439b4c6f80de01ac635c47f0a0a128a632c0f101de0cc2625c5d71fc1310e21c83b4970f0c6c6694b1389ca2c4a4d7c5d1170d224e0558892886f16fc21b445989ca11624d1c9af13452e2e2708b8a90471394411420d8bc2083210ec065043930e632c90da986f018c76845a38cb2168a202c1c31db9100e2028669080525e6368868900e2001c1104013829625e41cc8e6b0f16004c0028fb6986b021c4414c3388c217d41e74c2f8cba135432583131dfd2ffe2708bfe982f016c73c8136982b072428e4c138b76249a607c5d904cd301602d836e9803042c77946bb8c023fa228ec4d308fa04b424686bb0a392ffe27f852a97fb073426c851697f32fe462b85c7181d2fe62de85c118212fd6028807e97db015c02d819c9703023c0468b8097c32abc6d84891899e136c4484bdf899e40da5d7c14d028e3242359c6b30d092e7e5fe84d509b62e9a106c53d041a15725cec1b502f92e660dc819c972b14f45b94b8f85020a0c15a825895b7085c56d4b85834a06840998b84971b0b24818426d847209b25c5c4fd20451aa63548ca51926320a5c3c5f50b652dee2e785c316f52e16047803697072e0c61084d717e12e0e26a84db18012e0606380d122052be60498af896e717642ae49a588aa269258ec0c701a60ae2589c13302d6068a411c16b10452c4623f86449613038458442d781960b5a435c2cf10d52c3606e8ec49613033c15c4b0783e2095a580c2cb05c92bee0df817c95f30cf401b4ae9853a0962573c349079920fe4338db1107d2b96150822e95bb2e7c11c8b30958b14e42ec8c8d0b6e07c4562486785921912263c4e5090e05ac4339003098d219e272886709860f3c0b58e6682cf059c2614ab58c562ad43124adb9c922af45644acf8c563c0477e4ac982660b92563c75b0b412b162db85fb04a12b0e2ae86410a7614f41748ac1826600da55ec2cd059e00da557c2d3155d2aee24b8644957311fc4334ab5885211c2557c2d5006d2ab601487f095530a8c1174a8180ca374a53cc631091529de0e88a3b89ae10fc28d49d385d60ba4164830087cb17041f2492582c60672473c48305aa1912453c2130505227e02d836f05920d0208dc11b023a1912449c4eb1f5d21ae0be819c90cf1394260483983c60672419cf690cd613941e6482f9fce038c050893e9047121c26147638c8e432a3aec0a104fd0f0624283ce83cb39840f283c11cc91c7e23e84cf14e51886014882288b305b4263445388b211b443e44378a62167a0ecc5910b1a289a013c2cb086e076419180270436184488b84e9063e19ac7b485bb0c42114c38f875d0ec62ad453f8357226d1d8e267865b0c920c64449882e8ebb2b145fa84db0eb91c7e274866b0b763da419186490cb21c7c2678763139e20be82e88390dbd1c7e274866b0b763da430889d3113e1964324831920ba1d7c53b871e88a7086c274866b0b763da418f80270c92448c4178abd08a64174584482f89d219ac2dd8f69147620cc453882e906716442528a9a905f192418c905d0ebe1dec57c873d0ec20ee42c18dff160e08dc87b8ebb06211886504862114251b7e28084628c43009c5058f690ec6281a21bcad103b2009c21b445397da134460a4437886e114c31084cf0b1a310a310c453063e1924310858d159a2c8c82e8ada8c43114c2c68b9c88a710dc22984cf0b1a294225ac30105c5114e10d84530b1a16442528aa688a71964324821b0b1a18bc81a8a14886f163452241d9859607621f5c35710cd09ae28090f683b3086c0ec888b04d60fac21b845315ba311423e83eb21fa236c417445383b209ac10d83eb086e236c10d84a504360fac87e888b08a61d8c55c8b7f124a2eba229c649096a2fe43bc872d0dbd10de1358a4687d713f464e426b894e086a0ecd11704361404892832306421294253825f21fa114c0ec8add173e31145f28319099e11f45ef41d98436445c28083230642129425384530436129c252912507aa0764267826b0b1e2f220eccf69224a086c280831f094e43f412f8323222e0c8476785e707aa192421b847d07d607648798439078621ac41990a511cd07660ec818f20aa0b9221bc26b172212d456482ad086d114e45c8463078630c4229862094ef1cc436f4a73a2aa1e3a516c21b124f13a433549258632249a46dc8db099e13445f848db9832136c5fc48a789a228aa44fc4db1459219e1aa8bae90370d5c40d482f985e2e7c6078319209d206e1aa8ba488c713a47f5866e88a719bc879860b1fcd0f0e231845301c5009e10d911709d205b427f90cd064631ac3358321004e301474083c301c51f6e5c78e308f3b128c3bfc38709591ce630c86e28dfb196426890f88dd7191421ec541087912de26a8a3a896b2e4418c8ac887d30edc259435b86ae0fa43d042ef890240c212fc5cd0b7e2b7210dc21b1716086c177825f13ad0bbe177825f043628fc12f8a6109aa097c1ad831f0c8e19642e1875f0e7a1cc482e82cb224a)) (q (ReplayFast.packedGroup 6 0x3fc40cc809301220ee40468001003600b4011802f170a13ac8558655011e06746d085a50a5a379c2ae4001a1460002041ce271d12386a000c7ef0002020c07d8caf0fea1f3c0cc8093011e1ff440787eb0f56055c0e483b91b4d03b611c80ec81f702444d7882881db024c0468091011e025c68c8d090772055c4294083a2120664015801b026e32bc85580830fb2209c63a8d1081070664000801b005604dc65780c70126024404187a70fa61f543f087d1077208e46aa8dc7029a397465f4083995e0664046808f1a2203ec3d8808311662264429882d025a025c0ab8ce0810732bc63983b9139d0006049808d0f8e100c85987d706ca006c015813707aa18440cc8819011e020c3dc87d9117e229446081cb025a03ec2c18d4d19c60e9c1d880ed030a31fc0008fc48107024c046840306ca0e3c00d802b026e0d3c6578c8921660f540cc87c50c22023c3e78d1101f60e9c0c28417067236943878ee30e321c8c1dd859b0fba020c3de88a9088e04b40c1408383322064323808d0106023c3b28bdf0e8e1ed442588ad1d4e072c6ff81570476160c2798ee51a0d1f76657831b062e21123ebc8190ca612b23e3c81908ba194c85984ac8f8b008c046802f003600b426587d70f8a2e143ec84d1099a1f1a3ebc08d011e23540ce87d709ba137c26c888f216622a23ebc7d709b613543e3c7d521661f723e2c4d909a642f485988be8f83203c88488048f63206404887b90f620ee43e391090f8103ee049808d011e03ec4308da7030e34323e0c7c1135e160c3e24183811a023c6a68d3b030633d2430c093011a023c07d8d3890a302340488f6c905342dc40c4655912e20a44e7419981a2031c0f181db09d2066486487ef11b2034406381db03c613a47cc812b10a2197440c831310c61fe446c80d1018e078c0ed84e91f3204ac4288313033242cc405865d1032191c32a848d092218c42a690c08cab1cc460987948333236406880c703c6076c2748f990256214432e88190332218418988630b1a232445b862f0ca9218e32388c1115a11f4267848d0cd61cc42dd879490c32064432858d10d1066646c80d1018e076c0f184e91f323cdc40591092156427c09588510cba2064323819910c62184410885788fa0c547fc419991b2034406381e303b613a47cc812b10a20c4c88490ab213e19740e388190c8e199c3838857116e066441248578cba0c4c84f86470ef21cb442b865d0626191c3338707033218bc8604857a17e1232428ccaf1032191c422884b109a133c32d847d0caa1234335864d0e6216ec42887951d9e0c642fe881d21562064427858d10ad20561898d8e9017224445284d1111d168e88488190c8e1ff440788150fd61fa411c880b0b260c543f98de30fea0ee471c84d10c2a168a84ed09d1031236685c80d1018e078a46ac023011a00bc015801b005a04dc2728b8490db32bc42c88d5099a196c06880c7011a023c43681e317020c4c0ce84eb025622ec450864b19161cc43ca88290b9623627eec5db1fb9354613282611aa13d962eb8f649d4719247514ac78472372236ec6410aed09b61368239158e1b7288fc5c920b5444e7758e1a81d30e6c074481990323aac8899117995e1faa889c0d301a23c5269bc08d011e067406880c703c613a47cc4cb189b20c5c32e81cd1b1d31d64268239118931ce11c884d077221220c2c1851a6d31c66398cb118e2097463a4cb184c209946584d2589b234927a5c0d301a20ca2790cce50a9e33ba772c06701da3b9265dcee306f532be048808f1e951e463c88f21108531ce6398caf04d232ea81bc53f206d443e23f84c89ffb177c7fe510d8bbe156a7e4c6590b82137c3b241c1806612147e481c1098126ee4d684d51375269e26c84d5134d442604880931eb1440e32c85bd218143f6282866ea1f30c7426c8764a1e719a431150db8d0601c21fcc3f91f8d43460f88af8a19714347c650c788d618aa85ac5d10bee42d431146ed8bb21bb485acfe90c4937ae7a98deb079d429629f90858c0a16ca7bcc3131c360cac11b8f78a0e719741898e4aa0cf13240de84a2a0bb0a84757822d03f20b8a82cc11b006d09b618a826ca09f07f412950438c8a0bde2bf8ea905ed40de302857685ef0a8417b822ca06b17841099038a06317842ae485d90ba19ba5f0cbe1006d4076302866ea01710d42168fbca00718142bc4feb88fe2b9a7f4cf6b0cdd3f8602a9018935f14fc4d74fd58bbe158a7e9c5f51f793f462b58f0098db107c63640e781ce01d27e7c29f04b11a063408e1a9f97192c26e87649a6f33c46a481831a6d3f0e7e08a6514e216045354fc19f82298c2c38a5e9f83160c2c68a689f6f07f41284faf83fa39f27cbc5c90b8a2a8277ac0cb01be11ca68ec4231de932061638306838307040ba4baf9a3a2ebc64042b181120a1c12e82b09303041c7cb48ef936e23bc0e88980853707dc14d822c9e7f235c0278f3b819a3972793c10303c53c067e6837b001f003c00a896a99a7174c6694efd89c213fc2614efb854608ca77bc4dd21813bbe2fe85769dbb103c2254ed189b2433a762c4dd1d7704b42484e9d892a0ed2733c7330e561c1c3a383331f82146a72cc66f0a0a38c621683cc9c4314fc2bc4af980ba2be21f8c3f120392ae62828ab89bff19740e5831708751efe14487be946b) (ReplayFast.packedGroup 6 0x43467a803f0aca1e5c6608cf08f2f042467180e500c202242ba8cf9051e1e5c3a68cdf035a2112132c10518d20424671810d19ea033446a8ce711b2099411748d9820a31a40868cf50212338c46a8ce7019a2d3467888d9045d2d360848ce3020a31a40868cf501ca004a46cc10518d2043467a810919c623540fd8ce684cb10442098cf104ca33da46ac089051a20b43cb48d1829623260a28cde847f0a1c12e8f15047d23160d981b1035a337c6708fb319c5230e38688611c5e3864678856507360dfa460c2a70872071c1d6810e917f0ea467a48b799da3b3467248b38b320962008c011044122c6034810501c522b6144828d19d63c7c67448a9905a414244cc34120651d6667682f519bd1c3e0d5849b19bd165e1c88cef00a20e3c03f4595820641446348897094300fc45242bd807e3f120fcc1ef03f20ba20fdc1fb03f21f6203dc41d094233da024c335112e10441bc854f00920cd4387870b057a33cc38b868d0e2a1d6444b88a518d201ec2ca842f19d6186444c8596914b03cc03a48998ace33e42b58ce7054601b438b868d00023efc634810320e1165603d8299013306e404c407b80f633bc19a889719f220642b3902f0c2633ac38a80790eb23c842ca865313a503e607c8619089d225e1cc839118d2224603d8cee911f0974159486985ea33b2432c8d719c9218e14d886185e233b242bc08919b9214e674902b19c1213e00a8042909b03e4148839918d9212e67783ed1a39212607a81ad04a9128620b841119e633d40498dd28897112c6748cd90daa1bec2f685990b3a33cc25f8e70889710c40e280692082040c67181ab0942337a059c0b30ad2336436a86fb106216642ce8cf3089639c2418c6150ad20a242f542558c2a15a414488250112021c0068ce919c239bc110830f053a096c36a82550df616642f64825851201944b5869d0dc6079c0f6874104b633a42f690291cfa166418590cc8f8b15a441287c48897069c060844b08720eac8288ce3035206b442443ab885601bc30a85690512410467481ed19b239bc36a8ec904ba1bec3418ce50bda166477383ed19de3efc1d58c688897030467a881919e220c4225484999ee12fc670444b868610ac30a8e5307a60f542cc844b1eb61d04392483199ea2064678883119c206bc0d88cdf108b128467b4831897e33dc0d98cdf026233b2416c4151057104c414ccf9104f19b467b48258006003475e46958116103c34a48198c2e0a2c2b3839708220dfc83e8714836f206467181b71043047c67081b1103b126c67b481983523264670480f8cda33e2402c0010c26185467a8ceb052e1e323fec56d066a107c1c047f5814206923f5c5db21d91f5e32c87d68fcb0b8c74d87e180b204da3eec315058e426a3ecc4950c89099624f8ea884c30984132825d19fd098667d82611af1059e27281668faf196c32e8b4c8fab41846ad47d38fa635841ee8cf48fa70f841eb8cf28fa30cd481747cf80420e321bac05d06e91f1e1eb8edc8f8b0a4434a47c1863634923dec5f51c411ee643c829b135d1ed60df83108ebf1e9c3af47b189aa13644ab47a78f4e07440e589508f4f28340e489588ebf240447b81cd11d11c6609281748dfb173472545178b962a620e9c1d103a6145a2d2c319063625a22d1c05100f90d6e082808084c7405c1b6412f8ba216d42fb90b50cde188c277851f025d066626e84df17d506162e086fc8047110c28d4001a22e0c0c01181850002066440c808d0056006c047826311aa0d6c4648587118640e46d0813684c7061485591170a9606641314023a22e066401181850a9642ac131459b862a08e4156868084c70234047819d0f9e1fa46a087c08047196c0c291090002066440c8023011a00bc00d802d0256098c2cd87e521562e1484f883109d222dc18a8ff511a1166e18184af030a4424000819910320234015801b011e161c09b8da12156427c1ad90390ac622c4415834f088f0c545ef435b830a42ac00082030b45098e015801b02fe04da0c2c001213a20120c1c47d01f704b42464001833220640468091011e00040ce88d501f6060c4629109135e431446041839032000400d8199011a00b4011802f170a03ec2758caf1912023c0ce812b0f8a191c0c191092156214c459865510ae20b20c1c0fb012220a44d7880e81f703ec000801b033202340168023005e2e1427587c510321fbc3fa808d011e067409588d5195e006c0168023005e2e1427484eb030a0c4c64485c103061704046808f033a04ac46a8caf003600b4011802f170a13ac0c28313003602340168023005e2e142748caf1912023c0ce86470eca1e5437f873104c61ed474f88a884c704ac8584185803600bc1ba8c8901260244425884d1092213c23e83570b960d6c1dc8de91ffe080c1318851103903ee0008199011a023c0ce8caf11aa04ac3e288190c8e42ac07d884b109a207464587310ebe211207dc00100360664046802d004600bc5c284eb215619546578c89011e067446a812b0f8a206432380fb104e209464587310f2a0c4c41040fb8002006c0cc808d005a008c0178b8509d642ac32a84e9195e3224047819d11aa04ac3e288190c8e0c540c180fb2126223a0c1c8a51fea22fa07dc239062a000400d8199011a00b4011802f170a13ac8558655195e32243e288190c8e))) (q (q (ReplayFast.packedGroup 6 0x33c467c8cf70ada06c442b4303817e047c09180f70d6633d421384230992338407b8cf5084633cc2138cf70962109467c857d19ce03dc67a842519e215b45264285850a23646764285881a02fc6738065023e33840438017003a031434e87110d3e1adc75c8ee30e360a1467c83030856108c6788cf50ada213c1ddc40d019e0dec3be83ba8607047c6708087002e103405f8ce700ca031435b869f0e360a1467c87111dc6033c088801d006233cc1b882590606210c67b8431084e33c467a856d06723c4c1bd83bb98d20e3c03e437199e633e42068087002e019434f871b0e223b8c34e87410b3232341b884b119ee10c42138cf119ea15b419c85ed06f611041dd4371881a00cc00e83bf077a0ce419b83d519e233bc1d38370850b10340888031086610d42178cf119ee33cc258884306720a1235cc3d3079e138c26146b58b521912359c0250056004c07280f701c610a467a44f78242047c210841f19ee39cc67840bf90d202fa27ac5730c890a161df81b7860622ca0d3c0b519f2107c2b28087073606dc33b40bf806208b200bc017050a00c41168861002d02f60a08e6d1b4902ee1cc859718d102d62b88644802f02d4142811100660074012802b0062004c673829105120a3467c8ceb19d222b467a8017197222c46718c6901760c0c883830f19c202f412986a11e323394336860f007e33dc28980bf0246121c66f83d3029633cc78386b3108502fe2b280c3016a19147ce8cf107323f144638cf307aa441205ecce7052233e44138ce7051a33a41488cf90b5a33cc05d830f19c20c0c1448ceb0056005c0128cb919c622b467a80c3017e044428984b110861ae43a184f48177339c0098285051a33a41488cf9006209642d588e70651005e673829119f210bc679843319e20ce421a8cf7004a22b467a828d19d20a2467580c3017e02f405d8285022200c4303825304b209c4181830f19ca33840f484b110861ad435c80170e8600fc27b8c690a26069a456c29119f2004c21488ac8e7f1cfc27d48e3885e16a483d48d985e606da132c5690522088436a86fb04c91f1620a841f083633d46788cf301261e32039c3a300e51b46678856719e20cd4208838f06f63b8c39186130f251b0e0498013085a310c27cc29711610eae2198013053200044584227851203d40d581e904421b4475c873f093233dc20987e30a26215c0458ce919e616b473884af09e9075615280690026041400082c10c02038a0b8c2991de50586044825d0dc500e60098285051622c467540138026058401c83a319e905860b0801398d2004c67883ad02e1058601c8cf502c203de07980f7197d069e0248ce28027004c0e18cde802700e467a81b919c603dc20888d919ce01940d380cb002631a40df8ce1010e075411387111dc60dfc1c78080844f075401c8cf50372338c0e28cf70a26104446c8ce7034e0a246758227071e13e41bf4227807233d40dc8ce3082203dc009835b18d1075646c856b19cd00e601c8c69076600e463481718196020201cc03901de2d3201cc03919e20e6c0b0c16118ea3afc03b4039807205860dc81c319c6052c66f4039875205c4679808b11b2339c0e28cf71866069c06b80d1044e33e40b08ed31e0e01c46778ce50072001c19d8e51092a15942b7864512d6238c883828d19d641bc674416191b2339c03281a701be032c34186890d461ac483b86c3051a0a2467581b9038606fc1d5861f19c6337c6708477207a12c4288816103aa1a06189868082e30ea40b8426385221f120b8c34311b2339c0e280df01ba406c2b2826319de01041d080750d063b2466c8ce919ba39c483d847f02e207f60fe825899bb14fc2d6857884c7406c1a180df01960fb42398ee70a3214fc1314c3381be032c6098cf9038a33dc20e841919e233cc1a18cdd071e0e8480d8cef07da0b5c619847299bb02dc0e28cf7083a33c466e8683083233cc1a18075007201041d48cef07da409c16b4cfb84b20f4c1818f7499bb1a8c0dc81c3037e338c66f903d0f1503c607a80f1197f338c0248c6898eb069c0e181bf19be40f409f43ab8372070c0df8ce30756337a46cc86111b131ce430822c9827107c2108cf117d7126467b4b4d8372338a46cc0dd03f208b21d5ce1519c10a3e176822c844f0184148856912d61d3400390da816701bc00080e320820a14150829719d2339c675808903da089c11080f111c61b5405986fb07463d6c67a859d075633ca132c291081a17c2120c28f19f20a1c675824104c90af615e85651df50af605a88d919d63ab415e8ce491b30a1c46a4863800223644318ce891b30a1c1478ceb19f204342148f1691ab0a6c674489182123cba024c1031302020472f8cf5075a3394678804911211e5e1c783a1071a0cec6774227800215ac2b48cf11e7a33e2005c00b001a089a387ccf901c2033420a841f0842106c67a8cf119ee33cc1c483870e1e14fc4d787c909fa11da387c5051ce10cf60d58758848302242ba8cf100ce039406780cb019a031c1208c69020e040c4588cf519c633ac2088619050e097437181ad0e1e33da120c1eb040615d4678856501ca033c01f839b00ea3f1434186850d1633cc36b87970d8e1ba4675828704ba090410382b30b323c8430c833d19ea0fb41e74797821a33d43cb8411082a33c42ba8cf88f2f) (ReplayFast.packedGroup 6 0x33c400b81238ad6003a03dc42f0b5a09640b983d2801f3f340078380808701ec0218cf900ca337c043800319e2005c012802b00260a64359812301c622c4084810d18d2338c67a814b0822220a091c04319f2019466f81af010e000c6788063002e103421784290d3e33cc67a8717024501ee0218cf900ca337c0d78087000633c4031801719d603c409f869f0e2e01ec217842919e633d4091c33901760de203dcceb01e2019466f81af002e021c031813f0d3e1d0c34b8ee900f60bb4091804319f219b467b81dd19d202cc67381ed00ca337c0d780170066004c27d84af096233cc1e985991e2a090a0eec06519be010c67c8ceb0cda33dc07881af002e021c031813f0d3e1d0c01984fb095e12c467985ad07a504fe0218cf9000633c409ec41d104d01ee67581230166339c0018cf100ca337c012802b002604f4206841100f6038c8288c690f0a338a09ecceb01e2019466f81af010e005c0888eec82470484021c0b319ce019466f81af000633c400b856d083e048c0018cf10166339c2b68111004a00ac009813d0086039407b80e319ea109c2118cf719e63c543c84043800633c420f80b319ce15b40328cdf035e021c03180170d3a1a7c75c8717008600541c0413d800633c420f80b319ce15b40328cdf035e021c00b82ed044a047e0018cf100ca337c08880250056004c07280f701c633d4213842319ee32f467940b38062002e1508c728007019466f81a7023e339c019802b004a0074032800b002e000c2b280b302460bb4009813d19d60ca4883878d19ea03dc42b8ce92056120c094413d800604f42b7801701661594005812305da00cc00e8025005600c40098db3065104f607880b304aa33e2091c297053a33ac67480f110ad047e00582ed006240fa059c01d016631a405bc3ad00fd02ce206806519be009401580130166052c6098ce319f20a9445480e2816702dc06080030aca019466f8017022204fc735897919ce15d408f40038066048c1c68003117d01ce73180b280072fac07b803302460e340328cdf0366104c00183ad18d1000e0198123071a0e3c0328cdf002e0444039813f1daa39ac0018c9080e700cc091838d071e120c00582ed00ca337c00b801302960e9c6718cef008204f4673807319f21a6482582a501120ca4094830f19d104f601882308247002c176806519be005c088801d00620384067840d086210ac2128433046a33dc6798cf519f2339c0d9808b01ee33b476a807300fa4154634814b19c501ce1c783ad04c631a2005c06519be005c088800b081a10c4215842519ee33cc67a81b3011603dc776400b803a048c0058cf500e639ec634407380e633ac0058cf50066048c241838d00ca337c0888013093233dc0d981411cd604f40a58ce320a214a423b84711ed2077209ec0f10aca019466f801712f2339c27a8575024a33e46708421186901ce0058cf50066048c1c680250056004c039810d0f1a05c478d870e80172fac07b803302460e342b2848300ca337c00b81110366104c776808700163384673812509e9048e09e8e6b0d120eb4634830319ce048c67583a71f7e33ba091c031002601cc14a812286070eb4634813d1cd61a243558eb9071e005c181837119d602dc0394371871e005c0dbc1b700e90c0e64981b7800e087a09ec06519be04f40d3c1b317d502ce0598cf8827b019466f8111028101ce14b806519be005c08880250056004c071878d116203940848cf518d2338c0a581ab027a30dc73580030d1201ca091c7c519f215d4117411f982633e2032c065023e04861528cf8823f019408f829719d5047e0918121006206dc673811f19e213d40a18230823f06dc67380f1060631a4676811f19c20484091801700620bd40d38230860701940668f7e850b0a7467441b789ee20840788254817f004c0594065823e33841b88cf100ca06c4422406580560094009828501c601946719051060633e44488ceb0c2e105407280bf19ce047c6708087077a2092032c30319f213dc03240c58a7e400a032c11f19c206a41de81b719e60c0c67c802b004a004c14280e301ca02fc6738065010e005c08880330062031434e86b70e82215c2f98ce90b3233ea1dec30319f202fc2b48ce686e306dc679830319f200ac0128013050a038c07280bf19ce019408f8ce1010e048c00b80330ada107c1de8ce303521a7424d87410d7216642f941b7860633e4015802500260a1407180e5017e339c032811f19c2021c00b81110062106c1b88cf10ada0ef467181a9018a1a7424d88570d6e1d0467b8ce9108606dc2f943bd81ca012482883bb912e31b46344371860633e420d802b004a004c14280e301ca02fc6738065023e33840438121002e39cc67b81b106e10c0e015802500260a1407180e5017e339c032811f19c2021c0918121002e00cc336864519ee06c41818cf308320dc6258873f01890c0e2d486b8850b02fc6738303050a33a408f8ce102460eec6788431085610cc67b84c919e633e40d884b10b3a0dc452743bb877a33d405f8ce706060a14674840d00ca047c6708087002e0eec67c8435085e33dc67981b101761c447718da4877707b4206811f19c2005c00e80430ada1b5442b871703620eec67b8339085a33ca1dec303050a33a420680cf017e339c08f8ce1002e00ac2128f39084e)) (q (ReplayFast.packedGroup 6 0x3c00080130ad215ac67c8cf105322442007c00f100e003c037806d0afa036433690f70581003e0078cf90002004c03d8ce700920a5c071407b80fa003c000803918d2004c78b840d071633c436e80bb19ea108c213886319e633dc07b8ead19ca01ec05940f7807231a4045839b027e01ec33b40bb807231a41cd8001000603dc0598ce503de226467781b700821c5c34688a480fb01f405bc12519cd02ce01c8c69073600fc2068f2280fb003c67c803918d2004c14880491e3633a40598cd91d921a0c03e8cf1083e014203ec03918d21e5c01c8c6900ea0104677833b074e0e32024c291000200e4634801301c21034024805119e21e34218842b19ea33dc679861307461a5413281b103da3384674830f20de07a4672405187361eda024c0390165003e000803918d2004c007829919ea038c07b8433085e33c46798f130e2a3ae43058fc5007e33948458ce719b233a4303906f061e0c2c3504039816e1594024803900a233aa01cc1f9009202dc2b2807d19e200e467c800100d2004c208839701760a8c071842f023e33cc3918339197501260828ceb020e33d403e8cf1072e104405b8565009203e43918ee306fd012601c8cf9020e33d40248ce30a26209a05bc07d19e2012467180b719ce15ac09080e5020a041c6758cf5044a0a2420883970376342c780412180fa33c405b8ce70ad600e467c80010092338c034801303f602ec675800f0532075467a80e319e610441cb8435067233dc1bd8e550f2502ee03e803919f2000403480130242038c21480bb19e9048601c812083f701f467880b719ce15ac0288ceb0c3207e2028c07d19e200e467c80010092338c0348013001e0a640ea8cf501c633cc07b8411072e10d419c8cf706f6144c7718723089241840288e5c816f00e467c804919c60a8c77d908d1552420419e8ce9003e339472e808900fa33c403380e5020a041c6758cf5050e0974208873880fb00e467c822700fa339c0fd8aa880fb00e467c83ab19d601f40838cf50c3202dc672804919c6098c39286e90e461b3c11380cd01e210cc009828903d2223c159821f19d2096c17688c118fa0ca41c6830b22b1098e113803919f20eac675807d020e33d430c80f10866090c1d6838c84870cec1a18cef19e60e743e34227848633a401c8cf9075633ac2ba8ce70aca01f40838cf50002012467180030462337c6768263044e3392131c069009e07c401b82db1f29090e01c8cf9075633ac2ba8ce70512159403e810719ea18640788cd90d9e1b9c4478ce5016f013c05b407d807233e4219800100d2004c76540398072159c678856919ce159403e80cd03f608ba03ec0390aca159c678856919ce0eb403e902d0f9d00e601c81f9930233d201cc03919e22064675835b007233c440c8ceb072e184c07b804919c60ec467781b70da23b8c67b87230d861f1c67940398bce00e42128cf50c2607e4675804919c610c467b842519ea144c1218a6914ae43cc2954243885633cc2128cf5019e0e1472b85a31e42100c8309141146107e601c842b19e6022c0248ce3086233dc0d6842519ea144c30980f7081a033c2f382a7051618a45348811070a11342d19060807300e4005cce703f2002a01cc03919ee1084000804919c6004c42484f919d500e600080390092338c0098243018206a467088050895090e1218ceb01e2304c12a42438002004c27c423180063bc46764225851210441cb856b01f21c8c77186cf1ebd07562178299116106ee0248ce30a2620720dbc41107223d0208fc04919c6104421a8cf70b2e144c07c40bb99e2339c14480f7081a206467c842f086a33cc67b80bb1fa2000c00981ad0366338c66f804918d2369438a87171d721a3408f81b682c333e421a8cf700ce03dc20681ef03ee33946748287037618640b041bb827e23120b8cceb0c3203c4219842b19f233cc11781ef03ee339434d8ce8827f06cc3ac412590c221e208fc2ed028903be29c8560816731a403dc0ef19c603dc67a80130dc9019614a8c7280870e94677804100020e3c212806f0026038c3c6845101ca33ac77380750b321a0c3848830802f19b467b841d19e210646798ce318d2052c1d4846f07da33bc1d088f8801f04340b840038066000c678804319c20494093800f081a107c20e841719f233dc67984bf0d6a0f4a007c00f19f201ec413400f827e01ec67b8025008633840dd8ceb1e6233d40018cf10166339c2b6811f00ca337c00b800f0356338c02483ba8377000c67880b319ce15b403d8cf7027e047c0328cdf002e0094015800f0356338c02481bb18d2213467a413f8166339c0018cf1027e0a9467c856d052e0a746758ce91032336467a86d50e2e41fc3fe8cf31c9e33ba09fc1210086338403d8cf7097e33cc25780b319ce000c678856d1e3a1674142411f804a00ac00980e501ee038c2138cf480f700c403d8ce705420a3c03d8ce70542019466f81b3008633840938125002e044408f8eed0112022c6748cf3061e332c2d78644823f00c408f8565045d01ee3d6813f19d6019466f81b30086338400b811100260a64359807b1dda07541768ce302120ca40b481da80f7010c6708033006202240458ce900f633ca0eac13f19d60a64359806519be06cc00b81111daa052c0ea8c6883bb15b4007413f81e2019466f81b30006) (ReplayFast.packedGroup 6 0x26ec26e84d91841004e0648ea502162be42034011a23a4464610400f8c961c7a006c5c90bd214cc136400b837e2e62002c3372091000e00182ed0022339c1188cdf000a003c0058ead19ca090446a400b80060bb40088ce70462337c01c8c69001a338c0a580050186003c0728ceb021e0a2c143800b19f233a46788e19057a15946798d451242212a001c01119ce08c466f803918d20034671814b000a003c07280030026010c6758287001633a467881f7073601dc00b86830d1e3382021c01119ce00141188cdf001e010c674824119ca07bc03240438022339c1188cdf007231a40068ce30296003c0728003002607dc00b8ce11e1200fc6728ecd04e2377a00bc30f20ea40a40be84e50fe9004600b823119be00e4634800d19c6052c00780e50022339478386850d8e00141448ceb0576096c10240178462337c01c8c69001a338c0a5800f01ca00446728f070d1a1c9c002829119f203244568cf50c220e8c3c98826802300141448ceb051a33a41488cf9001e033413881f1057617dc129400d800a003c0848ceb050e33a41458cf90512339c061803918d200344618682801b003c0848ceb001633c4002828919ce165445b400b800a0a1c674828b19f20a2467388611c5d0016007800b1152002c01c807b001e043c0308cf319c60034678823119be0334634805119ce001434186a31d92004423584690086005c67c4011a0361594008878a80c3106c20c8828800b338c0288ce70462337c01c8c69029601ec007810f00c2002c0068cf101ca01c4039800519de39442b289791cd61e2a028c061001e0334432823119be00e4634814b00f633ac030800f01ca03340098f070d061b5c043805119d1021e34586e90d061c2403d8ceb00c2002c0068cf1001e039470c8e2f0aca33e430a82b304b60e542cc85ea80f7002c00780cd002604343e2882b19e9018600582ed10c2339c416823119be003c01c8c6919ea41440868ce30f0a33aa006c41f083a20a2005c00d001501460f5823e801b00e4634801300a233940f4800f01ca033404386831d92087c176800d0dae01ec675823f19d208841188cdf016e40ac10e81af19c100360288ce503d2021c3418ec9043e003c072803918d2018407c800d0e99021e0288ce5007231a401f823119be003c072807100ea052c67183a320a101461188cdf001e032401c8c69000602e40a58ce320a2021c34180f719de014436a8eb90e2e02ec044808b19d2434467940bb807231a4007823119be052c671905101ca1f8c67b849919e20e647a6807c80a3003c1188cdf007231a405c814b19c64144043868301ee33bc02e80bb0e42042467580e50442087c2b280f900a233c412a861904860e9c44e8cf8817700e463480f719de003c06480c70006079c003803700fa0cec6784087807231a41188cdf0172052c671800f01ca01840018ec9001a1d3407c81af043e3acc67081e719d241d4814819104ea19aa006c089010e00346748ce1055e087a05cc07b19d608c466f800f007231a405b80b9036606ac67b8ce320a202ec678884d101d02ee11881a719bd02e603d8ceb0462337c01c8a8118d102de1188cdf001e039401c8c690112021c05c8ce919c20abc369407b8462337c00780e5007231a40848ce303561b4c176807b0112021c429407b8462337c007810919c606ac072803918d201846af4073807231a4020800f01ca00e46348003002603dc038905100f5014600780e50245003e0288cf1001e01cc21880b719ed01ce00780c100a233c4037803918d2004c05d8cdf035e06cc6708cf7011e01ca05dc051093a33c2007c11f19d20144678806f0026410400780bb19ce0a24078803918d20184060805119e210ac679808b0d3e1bec05f8cf5086633e430b86e304b6038408f8ce90bde166424a904e823f02fc67a80c100a233c400780bb19ce0a2401c8c6901e20184044885721061c442b287410d0e03dc677833b023e406c44e8cf319f2167430b85ee823f00e463480bf19ea1a1c07b8cef00a20e9c67840f780820e7c45240bf817e0144678806f084a004c0008eca817f33e40288cf1084a030401c80bf18d103060288cf100de004c6098cf9018233dc209841919ea33cc1528ed68183304c407405180a2030407b40f985da000c009813b1191014601c8c69001e03c405d8ce7051215ac02840f7801e02ec6738289007231a407880f70aca03e467c813d00a103e600780bb19ce0a2407880f881ef003c05d8ce7051203c407b8cf901f3107c0ee40f7801e02ec673803918d215ac4048799104d02f60308f4e81770a840368013017633d476b8cf301ee02f467840f7817633d40368013084a03da05ec0bb19ea01b400980bd19ee109c07bc00101c502f605d8cf500da003c01c8c6900260004071842919f2159c145879b016f02dc67640bb80da003c153803918d2004c00083a301c602ec0b88cf1103233e40b08435085e08d467b8cf305da04fc3ac80bd1b4a001438b868d00f902ee01c8c690746003c30c8439054e02ec6788575070a18a451340bb8aca103401c8c690746003c30c8013103233e421a842f19ee33cc7898ee30e4603e43c9851103c6338a007c00f19d502de46c81b319bd02ce1498b4e80fb0e64452407b91a2338a024c1e9007e229410386c90d15003e0078565016e))))) (q (q (q (ReplayFast.packedGroup 6 0x1602781ef076207847608f3f1cba033484082df05c20eb403c8067045e3cb412d856501ca033c06382ed00960ecc1c7806904ea178c2eb80b51b4241ac27c8037079e15c40888063000a022435286ad0d221c5c0a08df31a4e383404e8e028283107c1bf4089908214740a04005882a00141bf87130e2a39ac3a08841028202240d58da2800b001435688411b5d001638d86fb0112346c6f28def1be20f840024089882a0a2c30b85f080c7018c28c81410d5a1a9c38b82f5081e0dfc6fa80891bd90bd6709837d1c1508be06380690a6e08fa0f0c1ef03c2013c11741e19d9a0782150c6490c96309211fd15917c107860f7804f00d20b94164822d01a60a8c36e8383157906a63228117890e121401b406780ce3cfc17d82f5009e39740669081018e07bc03482e5022e08fa033cecd00cd03de1a48b8c810b34040f080851a05019e03380b59e7e0b240278e5d019a42040638069016a10f408c82e4816b013c72e8f3f0196031c0f7864505ca049c27c8485063e05f2033cf3f009e39740669081018e07bc0348067059202d408e82e4810b0f846ce4067809e39740669081020e039406780c7009601e472f83b1071e01a407b86dd0aee019c172853f0a8210f40d48133010906a61ea8d01079e364c1f08d0281ef3cfc0278e5d019a420406381ef00d215cc1c18aaf09f20b92042c04f1cba0334840810701ca033c02580791cbe0ec41c786cb0aee3cb429f854100ce02142f181a6810b35ac1e780f70a221d7a033cd05010a019a07bc6291ad6103c22487231dc603dc30c8a15127207244cf40f79b1a36241508d8680cf35c46cf8d8b1b32358c6ca828b00ce06a407b440f882210542078e0e8acf29c44ef82ad142d08be79d822e85eb0bd479f410d9b8a0384086454b8b8e110c30d85e70cde13bc470454787fe3f1a1e5c3cb220d14a65b78995039a2f4228ec1ab1b5109262eb8547049216ca28cc1af035636aa289c24b1e650e461c8852a8a13121c0944507837e3eb2281c0cb01be11da27dc9630b06257227cc069009a416227bc4df09b62622203cfb509ba136c4d042879aa2000a0a2c1c3028908560ce81a509ca2bea044c089050e1c42086c10d08ed011627384610c56101c07f8044841b178410a820d21c113d65c384d92001131e3208578808b101c022840084bf097c56a85c318a112fe2e3878e896313bc72141cb83961472250c1cd02ae11a63778c8088a31924211433b8676102c1c6444d86ca0f92225c74b09de2ff221ac6051f7910ce3b8874517f910c604a83f8877f0efc141442b83723d1210ac2150ab5109e320863f028604a2212d091141d08567f982150ac5108e26c8faa88430b0413d41879f961d1c3258351087e07ec28d818721cd106e38c8e8502e9105e230862a82a71984357874b02a60e8c28d43e3a20a13020ded0f1093606f481143df8bee43f21edc3db07be0f8c694440d8c8607f2205c50d20a5101630287c8851f14fc1474183899e060a1a1cf830685047e2c4811e873f0d2c47141c1878a0702018c031073d009e2a5802687f313647eb43f187461282073c5e31d1900ee01d80e687db108c1f843e78ba232721f2c5d31ef90f262e88fd2877f04041fc418b863a062a1dec64b0ce90eee2ee8b8e8757146441943a58c8e3f7a098c13108090e7e00e84c6873330a4133439589aa3a4a1c8c4e120c50e2e26b83e6870b133c1f243818b223a821bdc5c10ee50dce02c8e9485430e4c3e84233854208ca1b8c58317b90d6e31d830686a71934747402389ae008a1a1ce4704350cf628287b3026243c219cceeb19010cde117908b0a7a1572181c5d9218d0b562848f8c85a707447d042bd84520802159c64b1ff10abe269815714e501de32580768533139c7f7429586da0dcc02b8e608523141c0b3428f8c0a3ef42dc85d718f10a36324864b17690a167f5864484e314fc2a1825884db0d947a4426180b60dca0fbc1f704c233f2132c10903c5052e6de8d7b029632ca131c2ff1f1509761dc87db0b3d0956164883e8487135432582418cba2052077c5d301dd08fe1778036846b197416387748463141423f83c8844f22f45dd835317dd089632082d505a643847a442218a06087e305866e843b0d947ea4207840e259c1898964840f0c6418a897283f7192c77f4005883600120fccccf07b233320f0cd011b2506ee0dd81e1146107de04a82611aee09a46c241ed803e00c409b41eb85423dc20f3c031006a44bc7fe837283c342240dd83511441077609a81330879075602d8f60837719cc84441b794f23a3a0d3c40b09c60f4c201407d80fa104470b419f8342014c0cf417180b201540d141618372078409fc0cd0651014611c8050823b047471d413d8bae19aa09dc11902ed02be02980ae824b3d5432b4123890e12147244121824216042c48a208243288c2c78a5e823f161453140f9806a094412b829f022503de3e8841f0cf503c62ee87ea818700c400e821880ff013c03f40c18bb638ca05fc5d1192e01747be407b826a01ea05dc135201902e62fa8c4a816f42842af40978a6e451a045c6310c5a13747fc4087870e260a03dc211201901de26e812d1ff101ce0e8901080e317742f1847280cb0c742e7899a80c30c742e7809709be38da028c5bd2221010e2f085608073007409980fc802f) (q (ReplayFast.packedGroup 6 0x1cb42c08b3d15460c543bc41f9862a0c4c54841e9a186073e0908bd8838f160459e41af97822f1c0c9c581178505fe14e866b0bae3eda0b3c5c70b962f620afc05300aa4032023c659008e28920a8c20302564032079cbbd07d62f6a023c0f307be011a08ac64500df001c7cf4047940a045403782cb01e6011c29f8b10808f001c023811500de32bc16580f31f8214e43ef820f042e06a2023ca29144e045400380f300de08c465782cb1432054415382ad139a011c8048211041605cc71f81a882a3197c19587030e0a19f43a5854b094e287a0a6c6051895052e27f866e822b196451240f38cb6287206dc5451c61035e0908a268193174465b407da04601d664c90f080e743dc59e406f8cba27d2036c5d10c4d01ae0b38f4480d33a6428d40418cde179c18286390b4100fe5ce81a4807b0c6c2698a728077196c7204029800e04d456040258212336a00cc1f918ed005631a87a48013084c2f090d8800f1ea455684a5008200f43f68025038e035c06487ff03c607440038439001204ac127851b0e923fdc3c18353115d002680a806f00d234cc65440078fda1ffc0e880d70192078c02081c700de01a400390151951001e03687ed0ffe074406b80c903c600f400c817f0052036c0378149000e1b14363870d0d621a1401d80091a9a37546e88d171b4a064c6ec8da907e606bc08a806a801301cc014806f114a002401f80151a920b846db401588220de2003c03d02921fb43ff81d101ae03240f1804100e600a403a80f3002a001c0f4807d1a9a0b846dc40f380821ffc06b80c903c61fb40e8806d007a052403a807301e60534170814b1a9905366dc814b882215ac01281c700523b840a588ae81e701043ff80d70192078c3f681d1007a052403a8025038e00fc10282090b9a160c66088af18c6036626a890c80eb00940e380730fda01bc62f8d4905c236dc0f4803f040a082418c85cd0b063fd4457406d955a01bc03488d2808300f43f680d7019201b403480750ffe078c0e88ca1029234fc0208dc301ae03240f1806d00d232840378dc1004a01cc01482e11b6a00fc1f88cc100fa1a142c180151a61010606b80c903c601b40348ca100de37043ff8025155a00a421c83af1b7e010419a80d90d061a14386870b01e619342c18e8f045e0d72079c02906f9036606b80c903c601b455683af1b7e01a465080190052036c06c803b1f7e343c6dd819b1eee11d41f68893057d01d62528aac80d712bc0af403d8fda01bc036806b02a235fc01e81d10ffe01d420e84111b06147c6c0407580da01ac0348151191e01cc01487ed007a073c55681d1029a34ac1708d75007e01d434687270d061c34012828b01e6088c6c040f380de01b40358d7f075e3d8c6be403d804a0a2c3268e8f0f0e1abc036806b00d20544647806f1afe00a406b80c91ace053c0f186e5007a14446c088a501e61044144428b838e201a0a8c1c7100e2ab43f6815103a212943ff4151804a193474787870d5e00a406b80c900de01ac0a78151007a15ac6b781e30dca14842888d991b3603cc20988a505131a3439382238b0e113a012c81709522ab200ccaad038e1fb406b80c900de01b4012801903b612a425281370ffe1f340e6822311be1f2c45c812d1a7e15ac6a44223955a12943ff87cd0fda073418d81c704460a243268ef91d1d0a263e1812d115d088e55684a50ffe1f3426c87ed039a0c6c0128019026e035c06481db005201bc036806918fe34fc6a487f71fee2ff428d841d01e615ac3df86711f1238443278222838f00a40e387f0849f13543fb41c7838e12a440b41c7985226c40e38812845f135c23c41c78b1a200a0d9c0ab0bc60a0a0a5d099223502f61898c8080e71ea40e387ed049e06cc1178073157e20ea039c79f00d601a4590806d02960e3c71387870f121d2c3838073083a129463787ff1146074426684f3194a146c07980bd066101ce71387870e96129463787ff00e6228a117c24f045e1fb40d98025003234bc09b812b038e036406b8abf0652129489287ff06862fcc7fb82d2845f13bc0d9824f1a5e04ac0358069164201b40a581c700de129470487ff09aa08bc251847b091a1cc43c38e270ad615ec41e422f80de01b403587bb094506ce1278d2f025601ac0348b2100da052c0e3838f0cae1fb445c828b05be08bc3ff84d503a235ac652829f09de10740d98e090c8a1e8c23d848d0e661c1c1988c65017b0a2405e429f9a5e04ac16987470e56322c63788ca8517036406b8f8b1cd20ca2127c0d70192078c117c4a5038f195c0e38cd5049e04ac7458029051608bc3c0428b8052389c55f8836845f1cac645828a838f0a7c32b8e8b0fda035c06481e303b6071c0148abf106e08bc31083191aad08be1a78aeb045e178c2938c9a853f2afc32b8e8b005220dc3278e8f0f021cac66a815d051731bc43b424f80d601a435487ae845f21bc446887283df05b408b90090796116208bc643022e093c18841e18c82190c2bd88550db907662d885b7053e3eda0d5c29d08190506302885c8223049c07e40e58a7a07bc2ae40b58642188c312866f06463ca204ec1c50cdd022604481d90d26298a044ca710cf228a2033c19d043605f2031c4bb085a2b9a002c04f03de078479f8e5d019a420416f83ad00f208bc796804b000a09fc81b831f1995) (ReplayFast.packedGroup 6 0x5645d3866f0bce1714023818109ca108c4c34181898219ac1db85d71d462eaa0acc5c5008e1dec38e878f1dd61de439683571ffe124423d863b060e055426484c3076e139478687770302263204ac3131409010670d832b046e0a9c15690e3153d00f67ff86312181003e50d81590516003c02082090bb60a344fa82231d5606bc50e823b140a00f404a41af800e3d2c1334095979a2bd42508990807b11f4023852f12a6055c01e8af10396245a01ec2c70ca218f4640403b8b060e644c8400f808208242ed828d008e003c5d88b35176a2ef45b181cf00762a6c2e68e45131206bc269878f1dd6055c87b84ef06b600f201dc0410412003c59a8b631c8e26245d884d3177a073c5da828d05122ecc0e6803b0b7e05fc5dc403b808e433c277858321ee2eda007c209008200ec145809502b2268c0fc828d008e003c5e08bc916ca2a745df898b0b9a0734147400f83f20a34023847d045e003c5b88a9112fa173414a82ae801f003c2e6807312d22a7c2fb81570f5a10ca117c1f9008e2da45508bcb131e055c21984ef21ee2f5433785e70bee42a45eb415980823da41044095851600ec1048041045e096c1468047119e088c265817f012a2f245b28bbf02b22f140e685bf051f433c277858321ee2f0a04ac28d0bb6391400785bf179e264c5f28b6d02ae10cc27790f706e1003e23e82230bb63914023800f16e2265c5e981570f822f7c3c7866708720d3c39a86bf097202541fc400f8446176c7228047051e25f40ab800f052b13bc87b81c6851f11f42ed8e45008e2f7c3ca834f0e96160c1478439052a0abc3e084ef210d0a564c68991226a1452147c0470cce1afc383878f0e6a176c722828f02ae0abc25c84ef076e43dc201843117990a3e4c885fd198d08be5e08bcb0bb63914117898e85170824060804080e717342df8aa48077010410485db051a2cec5a18b2705162a1418c85cd00762ce47228975039a01ca01dcb3b008208241458a85166e133c23e846109ce00ec59b84cf008e0c642e6847d0bb6417c7ff858315c20d3c59e840121ee03dc732403b9676173418c8b370412010414680470bee00ec82f8ae085172cdc1448b390bb639144ba828b123d01ce0238ed109de160c039428b839a133c6c8812d0c9a3fdc59e91351f410a2627388ce849f1754842423d82ae060c8028c808413286c0448041051a27d41118209144e011c7cb823d14f6287450282ad20d108f60238bc116d22a84267911e841328742f18e331c8e08ec104899517a2072c49a42098bc619ac2658e470446011c2e2878f04123bac4a981571901082623e85e30cd6132c11180470f2a1cc410489e08477263c5e5822f839624c2111c31303f20c5c723897c8413435c8ab41e982ae0ce20e7c315062e2a6c723898882b32a74723898a812b02541db84028227178c05582808077001c08985d509ce10243378325064e13bc1e1803b076e0a5420040418082286209ec29d1a5a04f47d7404182b2010414681cf17622ed40978bb9166a2d8c1dc83130b961344023892d03d214045d9820583a23c320f4c2050cdd073e0ac8041051a07a40978209143a0d5c2e580eb039e2db2104cb3701d62cfa0f4cbc116762da423e8313041243dc0f484ef1c862f5a104cb3b16d20c4c5e0847d09b62f541048bd70a66088c258866e84470ee42e08313008e3f62104cb3b16d20c4c5e085f70cde13bc06d8237211a082431983050dee3b3c3a5893105a62f2a104c5f70cde13bc0e285d116762da4189847d008e088c1178209060a14b437b85b10e7a0fa2117c2c505fe126c17e40db9ef6036c1f3422396762da4189804715e60ca4163829d041214b41f3415982b228620f4c5fd03d108263b38f8f0de60edc18282371ef506be2c18bb6830b160c511415982b20a34023818517822ec45e4881b16ca172c26d83130ef21e0c39681b6830b0564020828d09a228842e58185035e2ee443a8bbd16c60ee429883131a6a08e454d85830bba0e645db41af89a211f40d790f709de08245b6885f077212cc39d83990ec217748578a9084130d5c2e581cf86262f7a0d7c1af039d08162f38ea2835f172c02381ae83d314fc1e48e53027a410a0e7cb71038f160c5b54185808205fe00385d10bee188c06485b51fd1056e0038fe882b3010459d8b43166e2cd41ab85cb17be2c9c4238319150a17742c183991679035e09e86448083286450e804101ae286c075c3b909a20d5c23e815d0e5e1ca43b08735086e207c25940d781ae2892020c0d70db627d41468bb517ae071c5e083b908fa13445ec887f10f6011c25f877b0f2a06147218eeb0eb61c7433e874b02ae05640ad84ef196a263c3378bd50bce01040bf859f047a08ec5e58535190613c41c5854b06b203ac76341c786262da20d7c47d06ae136c1898ffe82ff001c440866f04420a948808fe71dea11cc080893e81af035c31f813d02fe064e302828f0af105fe50c8a1b039e289c0c981c702fe0c4c4ed413d95ce018c7c040d7827a19a40d780d6838f0d5c0b38bde835f14fc30284351ca6410a09ec13d1ca63d4c1e6834b01ae191430282f682ff2cec0e38b40827b0a340bf90c3027a06bc5d28bad17462a645d485c9099e06ec10241afa18604f40d790c3051a07a450d84d102ce0d5c1028b41088e2a9a102c04702ba))) (q (q (ReplayFast.packedGroup 6 0x3f0450789030c8e07441c3903705a6298432c837d06260c7c4fd437d947e135421d87650c3243921bcce8d18750dce6cb835886e3269c26e89b485a716f4530415182a2283a146c11d0c89088e240835283f3046409b41af835e07e44c441b1836213dc5d1421f93220c7455142098bb6105a0fcc1af09b22eca09ec5f70ba204f20e7c29d01b505a611c8d7282b32bec8a5413d827a036a0a8c4d9039a191c18d83a50f821c1c30c8332828b08441058036822f033c06f81da81cf039c08b83d907ae347a08bcdfb07c2348200cc01911560f5c1f08c7a81cf348c70083dd1bf9035e286821e807f00fc0d140778c0e01da020c7890e0e1e043788b3917a22d9c0208af0814b181471e400b80163d1204ac1f9164e0c64542407786b6082407181011f7501ce06880dd01be06fc0dc809506b601ae1fe8da0807707b4174402382ee04ec061900c801f286c502800f00460c8401d8caf064601dc1a18f6f09c6432c07180a500d6003c1918f6f09c632bc19080e3014a11941a181af05960a340238a2101ae01cc3bc872d12a628740c188f881af0d0c2ed80470bee189c15380e701ae1bf44b440e7808e1bf454f40d7839a17dc0ac866f08961c12052c4650bb632bc1658227014a189c141851308be08447b0840280ef00ec5cf8023028a003c165828d008e288406b80e7044601ac3bc875502d201dc23f86450a5a06ec0fd81510aa101de5cf804700ee3eac08b416987be13b480f40e7a1960c8c65782cb0bba233c113839909da14141ef847f21fa0c7c3228e83220a443c187827d041615247ca90de81af432c89280d7025e086a06bc0d7039e0c8c657832101c6177406b822701420e64141827f040608dc08b8a1906ae039c29785510ea21d5c3ad87310e9605745e2892f0b42207c169411782d22e9a003c007022d06a600381a8816b001c05a423f800e08fa1aec00706e50836003820c844b001c1124123800e048a0f3c00703cd0476003811c86b7001c8804359800e10f21a9c0070dd5077600381dc8697001c44c4339800e3fca19ac007181d0cc600386ec865f001c6004305800e1aea17dc00715850be60038b8485ef001c56d4255800e095217ac00708c50bb60038abc85ab001c1e142c5800e114a15fc007155d0ac6003882e855f001c7fe42ab800e4382154c00721dd0a7e0039040852b001c43e428b800e32e2113c0071e3108260038fe6838f001c7b541bd800e39220c4c0071c99038e00380e2806f001c01b4167800e38a20acc0070bb60c842fb832310fa0cbc2329064828b00ec25640f38bba0e62073cbc301d62f7203bc987052a262a01dc4a7004600ec5b48b7104d6071a01dc023001e03040738145195e00ec49b826b0b0624ca01dc0e7004600ec03b81cf0bee3b3a03bc1b1051a011c3ca87790d7a1cc43c1807701e6265c09681c9091e062423d847d02aa3bf45e440778362011c0db90c106ae18c403b8986807701ac18d85dd0076265a0a2c4e900be407c01340e7801e2f6c073898f12620c6c0e4831f0411039e011800f000e220419186de8047286c502828b02ce06bc007828d02b22f644ca8bd10a5224d418d82cb025a06f411385bb00460514073824b178e3d5c3998182844f04b418d82cb008e13d4768807702aa13bc23d847d062219bc3228bc701ce31f20dec047037a089c0fd4159944217141458167035e0a3414f88f90636011c0ac429f8516254a14ac0eb13250a2e513800f02ce0d0c51081bd08de2e7c1b6828d0516011c82d8a7a851f15148ac428b8686035c892911514320d5c0b484431c0e07be7928a2482d32f3c0758bbe81af001c03d8caf0596175c125900903de05a403780d70b6d0a2627187b2850b0c0458041bd8b9617145d641458b7e17145f1406b8b4a25f418e8a90804717342e28aa6801f01ac011800f05aa06f4271847f0a0a0f7c87e90f7051213241cf8ee7079e0a14251803305f205120dec06b004606f40074289837e05d4243841a84cf13fc77e83c1098901ae011800f1ed2139423f850521fa2ae487b806b220a3d7487841bd8a0a06f2121c315218108ee272901e845f3b9c26442238b9a145a104cd5715e506f687b81bc839f172c2df8baa8363137426d8986835b17040e88be88317001c19384628047008c50d418182aa1eca011c02307aa27d4007828d008e088c0b38181035e06b4444888517b22dbc5e88529132a039c55385cd21f21e3c33386ff1dd61afc21d8243219e0aac15484131e1e06c40c58308835b059c0c081af035a28120d7c4dd09aa26320d6c28d035a003c07380228303289c502828d0046059c7238181035b011c88f89cc8303135450f4167894e02220acc1c91e1903d67d384c4804702244fa800f051a011c510802317762eb41138b6f02ce136c18984a717a21de43aa80f5185e3ffc095848905fe080c17340f58a0a11fc5b7804700d614a478640238112003c0118b9f09fe42e47a18159174603d427b415989fe3d0c85c84dd09b6261c07ac0951d563d1204ac00701be3bd48804023801e141450d828d13ea022451084a7008e171404a878f1dd61de439687550eca1db43a3815916c2216c5b383570a9623840118fff0922320c07a81ad0c76122420c82b10609056600789f50112288414684a7012a011c88f81591532003c23f828d13ea) (ReplayFast.packedGroup 6 0x122a200c4dd09aa25621fcc31d0636272a1f1c37d00020cd21edc31504723ffc31b90a6877f0c5c18a894c874f196482f40838472020a1bec65306fa0224079c00101e50df63298089001e16440568001073217f413585bb0bb643f45f38ab106fa16444eb905f08490df65828b1b162a2bf41c28b0e86d302b44f44307863a3bda173c3bf06ed0afe31f84ff07c6052a07fc363221902be140827d01fe02ba112ccd31eb2181c1e641b7823604da072c2bf0b0e10b2056c0ad00020b9c20b81b7086a0894164821307ce095422a84830826050c07284a505c210cc0948155063e0cdc18382bf0b0e3872183c435074e0e943af86f906fa1f5c86086330c9a0c1c4fe433786320c4c4e442bf88be107a112c00105ce105c0db80ad0fbe1294219822506d20d8415f821d08b210d418f83370aa60bec3af83a706360c4c4a743a79e160e9219bc7df000240c411f8f8b1d6a08061788200844b02b42b1821d0abe19a423285e10a7a14ec3ef8459000212943238435063e1f5c05b8029035a4304786864d07f106de17380ad00020e9c24480ad05ce1764192841700020c9c0a2862b066e05fc865813901c603fc20083a70c46179c08282a7044a156c1da863f0a5a44141f3843d094a1274170831f045604a40aa81b70cc606b458983db06320c4c4e78a8715122b2c54543db9412282c5038acb142506de2048aab08760cac37f87010de21cac3c18e8f036e18cc32683db060e2d1221dcb7b139e17045494409874a1c1c37c832b0812430432e865916591026319864d060e2caa1d3c5d900020c9419381450c462dcc89d84090c7e050c33683a70945105e17380ad000214dc1c388e7130608a4155825522810b9e056800105ce10ec17384170836000405686530912432c2ec855b0c7e14ec1c6848e85cf105c20d80ad0ca6000489d8b730942050c179833900b60b9a250cb730c7e44ec19d848f8946140425644898aae095220bc0ad0ca6000429b88e707ce105a22cc4590b0e37dc53644018bb209b41b2853b0801116622c8c550b82302a232c465220a43f2242c5010a5511e632c8a6c88cb14147d844638b86430222fc5bd0b922b5a22cc5bd0b8e30221c0c38117f6136c60e44558aaa0952229c4530b262734512823913e9114e76d89dc889f29042c38a44889728ac26f89568893136c4aa4119823239da223c5e1114d10d621a8a14887b0b2400082fd0877050c1f344358b0e2842219c4310b0e295c26a8a408863296c26a8a44885b387c4ee441f98aa170c56c441d819a038423a441b8836194c3608a268837164c2c58a6888330c544e54005800a157a20bc5370aba45042ef889f13a510565ee85c3154506c632c8414833306c42c58198882b1d947e487fa877f0efc2b144138a72239a208c2530526335a207c00105560ce42ad422b8456135426b8a2a845708ac51e44098bb200042b18b950555100620181a7161226921fcc8ef039207344a143f3839a28ea1f8cfb904fd039632080e487db00041f5c33906963d221f4c07f17ea158a1f3c1bd0a760952072c0e505f90f86232845501c50f762c58a5681cb039457243d99d06046a1ebc4db13390f2674188e6815b0c7c056413980020f5a056c0ad027212940c242078b820ee40ab89128273081c05681390bee0e7e1cf890314aa06144fd8a0f14be298432e81d10626193470882a70db20f621cfc6470b06308c4fe89051422299c32e81d1062616fc1e4839f1e190f260c285db0db20a9c72283c887b328c426b85c121810f5e2ee83cb844e18aa103cecf015a061409c8647040e18a41538fdd0c4616ec1eb8a551462135c1e543d78c8e160c1cf89fd20e628421e5c9fb20e6283a1e4c6530c8e160c61184fb13fa32c45084207815a061409c8001042906b610381ad062e0c7454143c3806a008410c43c18ca6160c27d81cd14210ece2c185cb14650e7e2c18c230703135c519429188fe0a420c2c381030a0e04510422b89aa203210ac327064a0512002c0050769051622b846b01c502b60a281390002085407080cf08ae17fc31480ad073108561648145070e04e4777822b073e085409c80010c7e15042b8862905e207147c582e5044e030c1ae422b828a0e7c1158139000211ac1d8c32701c50e7e09c8145070e2d620d6c31b040d051609c85fd028a109409c864700020e6400790fd063e17442ee85db0b221f5c5f38a55120628c453081ad13ad085687b8138814f0074053821486ff18747d141e58bb6082407f81e481170c6c045414f8bb63f920a2c26b0273194c09c8fc2811704b404541398272194c25280888273053c2c68653028a022452d8a1512c20e1c4848a45039a0c6c26c8647025a3fdc5fe84ef0272022c2df903714d904e60968d911d1e29443c3847f0d5e04e425141458ca6053c2c686470112296c50a8387148a24240e881450c5a40dc53685bf06fe0c4c18f8a0086ff13547864145829e163432980891212074416484d5070e000474787810f0e1d4c3a5851b087240dc1bf82ef14da0ba432c85bf0a62080c0a285510f420c641a78a37193627721c5c65921810b4e08c817a829f194c04484a505a504e609c814e85a70b4c52a437f8592000409a81dd051a08a42bd414583a2135439b90c109de2b446cb814485a70b4c531437d82d61422169c6530112)) (q (ReplayFast.packedGroup 6 0x25720a7c03d008226640d3814f1bc616340c241a7829e161c0d384d509ba26da0d3cc1d09b226a2067c413019d06662de8a34830f02b44f7416f807a3f020a7c14f1356136460f414f89aa13744dc41059fc63b3a067cbef09be26aa01ec1050082033c01e845d19360d9c1af80ad0ca6000417684b504160c041834105819e00f40208199020a05bc1f7814f07f2061c18981a700be090a0a7c5dd228a053a082c04108ce0664115803d02de0fbc08283f9030e0c4c19581a7876628c42e08a60820b010401e845708d60c8c082419981e600f20a7c3230271033e01e8041029e032c067846b0271027e108809f050505be05686530331053e01e85dd0082451401e85dd008200041cc84a5020a0c8c1cf8001041a43240d38033079e05bc27641058bba000411383050c4900f602084a5029e176401e8041015a194c0008301081243641729151041e04cc1f6403d8082053c2ec9145034e087c056865306020d94065846b06060414153803d1cd20a64864403d9332010405681ad1e8a141424c87d7076a0d3c01e864d0ebe4304708843a86cb1764000904506ee189479c83af075219b47028f4885330f74276416f890e142c0b784c883cb197432c89fe834f176422e821d06ca09b436c8edf0a76069a0a7c041094a087c0a7821b030e3da44458299015a0fe411581e5062a275a14cc21f029e086c2c18381015a191c1fc89eb13b21f745334291852214147a2424384560caa0c3c65d0cb22d4c0c3414f843e02b43298243029e222c180829907f20b2c0f7432d83e200ea14cc1af077d090e10f83d50f620a6444583ef04860e9419587070cb2257c0e6832c877f19741df832b815a079686086310c9e193489081e520ae2c6214cc21f07aa1ec402080ad0db20a9c1f7824306561c1c1e083a51aae0a621e0c3ef078207344ad44098c820b34167840185563d221fcc9fb0b0627f2121c3f904850fbe507858314210f8e1fc824312a10f761658217041e39dc0b9840e87af141c0df902105c90f566118a54874f0a4423f882321bd0dc617182eb026a0bb218ec02905d10c1e01482ed05c90ae610781bd0052249210fc001066a087a14cc29914fa16fc53f42998b86173458d421f815a194c180821e84870c644a6421f808202b400085fd20ba131c2be857905c60b941c185430186016401b42098bfa15e20f7c2e305ca030c3f0403b859a00ea0f2c0ad13c506be22584dd089106164d383711835020e20087b114790106020841b008206bc21681af010601040c2821b001e432427284cb03ca0f5432383e31432289410489cd13ea07bc11c83151b91082632780471546090c59e41e589d643240074169858e05a20d7c083035e01040c283d5015a0c1c89441af87de176471981ae829f053c301820908c23a1c15c829917fe07920d7c0ad00820614041821f0c9a06bc02389cd12a6289418e8462843f06bc0238af5082a087c71240838082061404183a707de432427484e50082105c89443a78082061404184eb084906160568653030a06661808008830f197432c8b56818327645198a6713d628442e783a68107162c02080c1010606641eb89a8810703041ee8186807b020c01e85cf0b822b5a041cc0901062bfa01ec4090f023a3c316803d22410f762c580410c8e44a44ec895d1466299c22a83510cb2173c0328bdf076e3ea452641878182162c020912907ba27644ae8a3314ce11542e78186818303042c5804108a611564ec831d12b9114e22a845288131cac32387650812196461344558c9e010422a44538b160104229438b8c9e0e2a041cab316f2020c5a241b18c8e3a3c0d8878088ab162c1ee8a6713b2257432c901288a702b44f5442d89d210968648184857f138415f43f187e209f220bc58b07ba299c519838514990fbe020818487c702b44f043d587aa2a642e08aa487ab170c2e78baa81d303a41f7437d82023ee2020c37d206a010450d804107c6164c522404187c60df429b8425085a105c1018041140a107c02380ad04e627344f08a1909b6417a020ca05015a086c229821b012a107c023864700822e7c3b2866721821e04370864f08aa1da453a40418436025420f804707aa4434020834f09aa00f220bc42d07c6109420f837d015a450481c834f0bbe10f404a841709b62d8454c8bab15de020c59944559c4e2bda216c0ad084a0f8c20f8307808e27344f089530c9e0c1a212c3e306fa02b42c98455084a083c50a847913ba27bc536808320be280426e84cf059643344b0816d14a11096216837d07c6164c22a80ad228240e41a785df225e109221ec2cb01763e4a212c43d084a136c2678c0d156e2c0c5be8bf70106122c5a34425884a00f422f900d025612443178ffa884b2b34212848b82da0b2c866443d8ed6104c01e862d0879117e22f831306322a3222fca95062a2cba21ece8f0cfe1022216c59307c610c421e821b06fa0f8c2c98455015a27744f78a010c9e0c54216443d86fa0f8c2c9845f0879122624181bc88bf137426a841304e626e221ec37d07c6164c21e84558b76387481c443d8b260f8c3b5859307c602b44f7864f085b11e4860404184362bc45d380411c4d109632e865916b51026204803c830f19640c3441f883e2f8c2e18aa6883f16f42e48aa4882f011c01e441389ba136c4cf44098c6a) (ReplayFast.packedGroup 6 0xdc41058211060d009e0468093018e035401342f7859206dc17282f687bb0e240f043d9826604d416e83390c890f561858a6e87a319148ac848887833b3c2148104877f14fc11143b9841e14dc111cdb1044600da1d9c7d30faa35621d4cef109450e9624c90f6873f0e7c21f8445146d0e7e52d8441145d0e2e0d887d880e7071403943818abe02dc29e853b00510de6109808886d3016c0db43678cd20e621b2c05903ea19141ae853b04310d7e0198021026d0d3602d81f8868f177c1b18ae2865711bc19581ae868b03a4007426784ce0e8c1ce8cc48657031c06a8476861728e41dc8a5285f7137426789b285cb0b8c17280591cb50bde2b982fc847b0c5c11e426799920e846fe411195d6084c08882ea831714040c540f5864e138418f84ff029603d421783cf04ce00cc0ba42d98366044c14981fc8523449414842c3811a42b2157c091011a0a02151c15701790a8618887b5027506be07f81bd035d0a667ce84a2804b06cc012811284bb0a0473f82828487177406682b7081a09f211ac4e708c214042158484843f0f6409b418189c60602106c05b204d045e76781050852045c24241e7a01a103417441c1a15617842ae864122a20bea0d8c40b068d069e85c81a682a300b40a841af81fe0aba0d5c4e3038100c6019803081ff14ec07f41998c8e0a82051c30b0355004e051801280cb137c032418785921f920b7c5c104b9054600f81e6829f0bdc1b8411180b63d9a072c0e506360c4c47540fb870e0ed2072c8ed062e2472060cfcf0af901061a086cc807b425423f8352804f11dc201401593ba161c4ec4005804e02b43298301001200f400a83e3015a194c180802700820004060845f05962e4c5808e7722a20bdc099816d0672001421a831913b9001607f83610009030632980ad008200541f18301004e1994000858701ca0b2c5c98b011cee454417b813302da0ce41b080ff018200160a78383000a0d32072c337083227ca03dc6690c8a046c0884027815a054401e80e50c5e00543298041142a0c6c4b08e8f0f020c647e181870002066403d802715a503960b7858d007a03ec4fd81af0ca63f0c056800100f701ec16580e4835f163400a89d70632283a07dc0ad0b1a27a43278653007a3f0c0b78151002a0104323831513ae28fc747878113d20e1c07d81b1149505be2c6801512b60c6c5074151807a05440c3815102dd025e04b897706362ca20a8c03d0ca63f0c020803d002a05447138781033202b41c381e10002194c0d7820d12c106be18d8a1483330e1c056864f0c8e280418a831713ba258452280fb035e294207dc1e10e5603ea0a8c58d14aa0054331865f008202b40008653070e07840cc89fb02a2256c106c21b00f6039618084b505ca082c07241518b1a05420ccc3870b1a389c3c080ad062a0c5c4eb895b147e066452581af8a0a0e9a0ccc0ad03c21cac327864701f7322c23e812b046a0ba4296820b02ce1912072c1dd0519025e189831712fd005605680e5002a161c4f58001015a01040cc80970ca6083407d821e800b14dc8a983d1000a10bc2be419981ca00540b7c58d06d1022e323808b1ded03960b780e5002a16340cc8a3f0b1a135452a416f82de039400a81990b1a01040008a3f09ba133c26d895b149628c422d81a68333039432780150b1a440c530416f82de03960cc81af0082039405690350486086c0f24243812e196432d85370002293c10681a9041e00ea0ccc041035e378c072822b008200542c381991c4908b6043914305b106be00a858714ce1964020803d033203943278242833316f45338de30331039607281af002a161c05680010ca608b432c81e514ce0b2c07d422d835e005402080ad0002194c71282990b0e00f422784db04e628ca0d7c041007a06bc327822d0c6a1964483895f148604b4803422d808200f471281af835e378c0c284dd089d087e04382d9054608b4757803a836313f41d341a789fe0884337860d06b5005600a803d008202b40008653036229147e18187043e193c32c832b14b6135471382c3218216ec56881a7015637e423d847d18760e1c58981e10c8a0d4c0ee821105d10cae25280408587087c32c803d030e193c36d8763146d09de13b82c2836302b402081b1002a00043298299812e083407d41b1807a113c0c3821f0c9e196407281b1048710cc86041b1843e196401e81870c9e039486084db04e628da0a7c127019e06f207dc5370c8a033c18082f70969033e01a834502cd005612180e5007a010407d862f002a270c0c286591bc6033c8604015807a03ec317824301ca053c0d8844f09ba04b477b80151d1d06c607d82430082378c81a803d019e18bc0d88a6c829f00f448440fb8486039401e80ad029e03ec4b7838b138503ee12180e5007a02b407d8b1716162c8c48c8659025a3fd2072c03d00820a6422c80e50426087214ccde3206a313a07dc64f007a053c07d844f1212389c09690c1002b00543c040fb8c9e00f40a782430082378c81a82991c4e06c48608781185a18d439580fa8533193c01e81b1128d090e01e824312c22914484803d030e193c096803d1c4e36443c0872b091a124431a90c10b761b6c2a68378848700f44b084dd14890836000820c812f085c04b421f807a29b2106c1e107060bb20d3c03d0b7e29b20c2c9610b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x7e00a800906b6249a008c0150602002404280050bb2249c206814f006a00cc01084010959002604287d7002a00141808009019e13ac0398199003e1034008816101560c1c01982ef090203e401f416187a6113c52e8a1703a2119a07cc2df05b101ce00a84eb0602378c13985df212e01ca067c0150012021400287d70602236c07c801f081a033c1838a1703322fe4227846703a22972067c541019e19140f08383011103e600a8009010a0014180801f081a01ce0a78035045a12b200fc073002900267e18015010a00141808009003e13ac1398b81029e0d1c05ec2030939007e0428301000a002456f801e810b00540428f690bee11040e7866e810b12447e1801500e6021420683010a7206242e98009029e02f40ec803500660084257407380e63b6205ec4b101f2053a042cfc3002a0c0488485d3029e00d40198021081e106a00ac015010a43f4301850507be0c0419483d7038641e41174085802a021413585fd017a3f7425640bd802a021413590f70a1e0ca414e89af0309021600a81610fae00140f482fb148e05a411a8a03010a07940888a65017a26cc4b889c508fa0b1c32885bf21a905a60b0801502d2061627688cf03c905a60b0801506023b3c76c80cb02d204442ee818107e2187c252800f06da02041334181865a2ba20b4c00521d2007a0b0c01508820a5c06440dfa06e00144b18a03017b291c52e890b0396294a04bc6cd06ea0ba2045c53f032502166208945185627040e58c48803f114c53589f1140629bc5238a5307aa277c32885330c9611f40b4401788fe141487e82a50c1e102c2179066802b005400b8e2301be2c945af89c71742007c626846902aa055c1448c46803f112c11e4015802e005400f808b1741007e00b8e23002a007c248800508a60f4c62b8b5f138e304462986490a62108c6268ecf0896179c6188207188d007e00b8015003e0014538401f8a6e18142148c8d003e15fa00bc0df142e025c06f8161002a12441e9845303d202145018199002e199c37c89f10546060405e408583d2112c0cc8e3505f6021204bc0df142e005406f8161012e12440f4845307de258c532845114b9025e1f781e91d9e112c2f38605080e06643eb80970cce1e3c37c875b062e0c2c21b416182c2005481a848882c3124400a40df802a022e2488004803f0e243028e58802b12cc00a800514e2005406f80050115005600a8a71002a007c045c2bb13be297450189630ace285c2e484d9039a09040b08c5a802b007c00a8647035a28545008a5b12c2197421183e3093500560d680150b92061421a858713fa2904482865d01150f8e2268fc2803f007c538844b148e192c17d83e313be447c50b401f9f86007c317844b148a29444b08d911211007e226844b0ba614e42808f45038610ac767801f01960c0472e81b70d52161c48242a393e2258c50b82a314a512260028adf08a6277c5238963142e137424444bb8576277c5378a0312c6159c529823902ae36b225cc5310a66297a259cfc302230c0408844b184261f7a234c1cd08d1126e24d89dd0b9e28da257c40f202d07be18081ee893b12745384401867210020f2c00503ca29bc50b89df002e170c24444a1942e1284538448994de291c4f88a030472192c24444a194ba291c4b189df1406159c32585c919611136226841a893b29bc53589df1406159c0064317862e2d7224dc5c90b8e273a14ccecf0a020a621d3c77f074d112e5c581bf1db101ce49384a500e50c5e4f689c5054631120f4c44b130a0c5c5984097812e07a2248c4290189123e273811687a7330c2df8d12808b176c0228e651f1a0f4a1b5c5df0c820bb41b58560891b0a9c782448b9e86183a1adcecf0a02432c301861d1e960d6a220c5f7088107a61f18c0716aa314c4de8b1f187a07a425f40ed91ca1f9c42c8835114203b446644898896444c3c742bf857e42e40d444878826003a23ccee7074d03760f680dc877b18fc76785010b5604c425184a503610d5e1f18b83172e2bb45cd8b7f17122cc45c883570a5e1944163847d077911de2418e8488cf0f1c786422f8a0a11fc7a284a3037e08ba231c64b0845118624d8f4488bf1f7c0e0821a88b730fc6e64391858a0e4222cc5210855115646785dd03360a0a229c65d0cb22d72227c9231296245448d892b0b36252206fc1050a02037c7a2444b86360c4c4bd4085a23e0214786401f8042007c304860704a20f342db4449837e05e2042c0851229046e08d803688833dc4337443b975e350c65181491ad1051e0a38c9488670a1c6a7442d9c6219ba0d5c1ab0a922c42037c06f006e1bd42d885b70c120942214c1eb203904f62fb813d0cdd05be2ea8e32827711f40b740dda19a04ec06e82530f69109618987650cce1bfc37c8f788767110c06c40c199960302042c1c912d900661d9801902920212184c6671c961be41848b308833406c7a385b083ef07dc0a48c7088271f64074423d96be271c592894b186208f462343c788260f1a20bc35f04c102c601f80b1082b032c0be4413862a0c6459843c7951e0c4c54b40f98a8a03e41e3440d90da2332204cf7305010fe66108c3108862fc217dc2fb1832134c4d6422f893208ba1f7c5c70b8a301a137c60704dd0f8e32d865d16a10f1e1e38f8681cf43d41744093812602340738870860f) (ReplayFast.packedGroup 6 0x5400b804d00b62dd40268017002a00241648045162215c47c58ecf015d01160048015002e013463c82c905de0b4c022807c80b714dc0db8369042e4502026c01702220022022c53f04de101200bc01500b6005c00482c9022e005c0228211002a00241648099070e0134588850521460dca026c01501320e1c0048045002e082c10880c5009a037a04cc04506f2005a026c2c905de0c9c2808325044238d40c080f502d2023406382c103b603e485d852b094a01c2022c01500b6005c00a8045018a2c1c0618009009a061c04c80ed88fe1414179879c813303140bd807c809b011400a80c5002e2c1c0618009064e05d45c5807c808b00241648017002a085c00083b8802f005400480450076005c1938325219609ac87b85fd119e141401a84ed0a7e09c468a804d0775005e00480451f16274c00a80c50132005c057c47f0a0a03b200bc009002a01144e98017018a026405780888133034c7c5803b05920c940c08f0305320474029828104f619a404c8dc50909011600a804500b717f45bb826b095901164e981ed002a00240628257008a11fc2828f8b00b603b6781879c815f0e1c06f405b80120054164829902623e2a022c9d3002a031407e40358326219a00bc0150a6e274c1b49140802b00543b7801500762b9200ac009059200d408b8015219600241928327006a005c0f68259008a17741408199009b02341134045806a07b41af801700120054022821f0a92006c026805b10ce02bc25682151d3902be0048015064e0c948658035002e011410f801b01c6016c02681ed06be1524164846d094a121a022c035002e00542ec80af043a3a34256835f008902be01a835f002e002400a83272042432c1e780af2192423c27640af86be083489d401782fe005600b80151f86005c076803501de12b410e85e103da2ba40574017806a00241648017022f0b8417282fc802f03b400b803501da03f616981ed04ae01f2077c4a5091e045c60b86690ac503b601a80ef1f8500d600482c9006a403c17482110416053c07e88cf02f211dc09c8b11035603b209cc4ad21960c9c276845d027105e614785b507be05a207ec009059203f401a4169806e05e411f414f806a002416482e90422403c7678169119e17742fb8181029e002416484a503ca148c0078f611f2a03a20b4c0091d360b24174900f0422002416484a500fe003c7b08169020a0f0420580e882d3175c1de8fa3082500d6004803513a606b40ec83c303ca05fc056825f02d107968658ecf094a01fc007904d071a0dfc07441d993a600d400481ad0bb207940ec83df1d1a02b4874816883cb00d42ec8fed03c907660ec8008806b00d47e140ed8a0a43f4193910502ea443a01ac009059200d4076848f000a12820f2c00913a6076600081d881db00244e982c9006a001400b800901da07661f3817904a900d68848034839f085c00482c90a0212947c983e5020a03542058d9707cd05e6213832702f1072e1788f8a80c714fc0318644833309f413d85e100a6087a077c53906d203ba069c091011a031c0698420832b44240de80ee831f00b401785488313000419c41738bbe1572031d01d00c6430a0a7c04b00f209fa08cc341012d04461788e9a813f10746e2407d800a12ea004c00900fa0b2c657814f013e0c4425a8301032a04441098307119e0bbc7e14111801201f4165809f096a053c1888195060204cc8928caf06ca18fc24081890222086c80f826f080a3f0a088c009013e0c04657814f00fa04cc16584b506ca06241908311031e0c8c28084a50722022204fc11100fa00246578245029e04d4123811d05963b0c0148f9509461404256834122b214ec1778323096a09d47e18145110d01f600482cb013e11fc282807d062205cc1658caf060232647348b0109463e541ae409f80120b2c0cc807d829e002408c8245049632bc03e83232196177411380e3013e0c0473482130732087a03ec009029e3b0c08c8247053601f465783011cd2084c108811d1f861e743368b770111064e24f857e806b14e401a411980120b2c0888311060239a4580805903f104460048301059632bc7348b0100b207c408e85250c8a0d9429c811880fb01f40048caf05960c0417281111cd22c041058211023a07e409b8299201211da03ec1930012140416584e108fe129432281ef0a6e01f20c9c0090596064c0ccc2a10509064e00482cb195e3b3c63e8645060206240f741859212110c47d416b8636108a0b4ca6f148e258c50b8a5d0cb2118a008c9df148e29c40088a1682c3192c1fc8c66829f0a1400440fda01e3f0a07cc2c107e102f63ef8fc280470b2c18887b5004501ce07483b5001d00561098fc2801301cc004801515720f1411890a30a0a3da42258301000a0c1c1b883a7017903c61b583631fa9033e0fa8f9a810b05c407e403989ca05ac01c4073801200540428505203a01ca042c015001201cc0428015001208ec7e14085802a0024272866b0ba601ce55c850508f100d61e882e88043015413b401fa1ba29ac5018a3914ca277c1ea8a6f0c922b1a008c64b223d002600a8301010a0014004801f081a004487b850f065203340f1839901e205f481d8ac88023021400a800500123da4008801f0fae0d5c50183130332236c53589f11472291c5298a6f09721944163847d06f5)) (q (ReplayFast.packedGroup 6 0x340048015000a13ac00b8e9b01da0c9c0084005800a00340798005002e00540158091170219a4161402b801a005401581dd0012001481a82c905de00a4114801e8057002400a82c9001a00144e982110416088c00b82ef006e120c0a1879d0a1a109c0b183bf206a025c2568499018200ac1da804b00f2397c85d82f88057027c37284750fea028485d4005802a001401c801509ca005c0068009059200f423f8505026a1e741798e9a800b00ac00b800905920054206800d0122016c002402b801a005400482c905de00b401590f70bfa00bc0ee8029045200d2017c00d005a00ac00a89d306ce00ca016c009001a0054164801d0266120c02689d28057002400682c905de005401581dd005208a400f822905920bbc0de8087057a227c0ca8eb48057005c004800d05920bbc00a8e9b13a60f9c1ba80d715f60f34045802b013a021419282f101c615e41ac8055033a042c016402b801a002400a89d307ce0b241778afb06ea18340158055033a06e4197804f001a00b607d80888057003400489d307ce0d64796801fa272022200bc009063e0024164801f1c6a00ac108820b057e007c00a8927005613a413c8e35002e00341108009064a0c9c16482b1127e00bc0638f991d82025c17084a5001e01c4133402b802a007c02f800d04420024192832709d20b2417480d3026604d401e82b0803f005c006822100120c941938015003e00ac061802d011e05f416a81a6805b13a40b88e81043200b4071402b80120054493800d05920b8c1748133026a00ac85c835900dd00ae0048015064e0b241748133001a005c00f8221064a2bec740800101c5007e493801f00c609ac2f2401f924e13a416482e305d204d400f85e521ee0bc4104854303ba1504046852105f1007e3028ece802f00341108015124e13a400482c922a214dc2f0826b04e601ec00b820f0ab200fc170828d018e397425284730fb203a40494017802a002416482e90256249c2e985e11d6a003429b82bd04e6454403d912b08f616ec274803d051a1f5c4058005078e0acc45d400d80120c7c00b800d002a3da47e14017801a3cac00a400d802e007c004801505920034192908100560b8417e8327219600c4022820b119e2ba40cd90bb044e063c55d40458056005400482c90062007c192908105c20bf409a84971ea100c6004801f001a00ac00a8133002e011410983e7163a322432a837708721eac3f488010ff203643f7402b8012005c01583c90012005400f8017001a011419280770cd21394018820b15d20c9c8658afb0132089c3ae80e28133023406388388063005403b84e50cd200ac004801f002e0034022832505920f0c0678097064e00c42568145092a221a042c04b1e4e019a03bc02b0012005400f8017001a0b244678033078611fc067402b802a002400f8017001a011419282132192176426584e51e6a01dc015832711ce050c8658557084e038c0aa8197010a01fc03c8302810b14b42ec84ad028a0c0c31182a70bce0014874808500322d245f88b7f0c9641ca042c93d128224ec09d894880ef005400690c909ca007c1098009002e011403b80d1006101de004801f001a005410782c922a20faa022c2c909d20c9c02f90c90786030c0678045026a0864016818a808b13a47cc8085006612f417a400d801a3f0a008c17d21fd003600f8009002a0034099800107cd0036004801f0426011400b80150592454410180110cd2132c272807711ce109c0a181550322003472e8107013200141e340998fae313c15d80050ace0584725830915ba2a5a006c0050576159c21d8945122a248c4a5800d129101de0048017064e005400f8213041e0b248a8803106720d2c2ad4031811a031c0f1806680230054004801f0426011400b820f0592454401f803117ce1f5c0568010808b073c00f403f80663e64022401780120c7c00f8015002e3da480f85f709ca19bc064906f01b5005e00a8009003e005c7e14033810a00fc02a80b0802f018c16491510426083c29c9109002e06a432280330266049c73e832721fe13ac11240638592249c0b785d70ba6030c031813505c23cb47a8849705f9018e19384e91f32021457d84ff0296182403b401f80120c7c00a800905920ba400f8063064a115442882b721960ec2031c0631f8501f62d88645069210b2031c01f0382005200fc01500c601f404c8f69017a035406f801f09ca119200fc3c7003d037e00482c91622018c05e801500fa3ad4206800905920054174813505c6080411f40d5802a002416482e9026a04cc2ec8b731696103419c40bd80fa001204cc0991f8502be4ea84d513a102660048063002a0b2417482e3013213945c0847f07b10266004801505920ba409a8133031205cc00482c900c62f9c03e8c4f0c8a11ec3eb82e9025600141e382b3148d01f600a80bd1ed2407c272813c80c7000400a80090316018c7e1406f829606a42d3820080c70054493800905920ba479585d90ba61294082889f01aa0e0202dc53f049e018a026d12b1ea1005e2e98016808b0ce40d44017a21201ba00ac009063e00241648015002e0114178804d00b617741718211026e00ac1cc405b802a005c026805b16ea01f2022c00905920054022807d0422013417081b7026e0bdc172863f1b2e0a6428280de80fb00240e58016808b) (ReplayFast.packedGroup 6 0x3c3403485bb1c8a0e7a03ec011095229c203cc0111d5629c2016cf650059011e1c78078808706fc056401f8cb2007a003ccaf000d00d60078a0500fa00143f98047143600d40198a2711f2010c4e685c9094e3cac50f83b31431010e002807d006a098c4f087f30066289c0068a1b140a02a40238e470bc2010c50c84db0b8e109421e89f4806b00fc5028213139a0c64002807d143602a417f88f913c200d451184a7143e00c40e880b3144e17645a58e67143a11f40ae834f07ca289410d85c318720b1c4fa40b3940a0c6405480470b923c32054c64b143501f64a980ab143e1364007807d008e281418d88f903be02cc51380bb0fbe3f545128a1b069e16f405440bb944e287c0e68047143211bc22185c718c205aa059c8f90156287c4a98a05039a0c6c26c800f00fa17642b18e67069e3aec50d407d80fa1fcc01f82db001e084c1e889cd0a72170c512407d92a6281418d804700fa02ac50d80310c963c3203eca05039223e201ac537008e00d43ef9039227a40c420f85df144e273450c84a7143e286c47c844301b2281201ac5370cae00d430688d70af60b6c3ec40658cda0714823862480c314e42fb807c804b0184012806480a3014432b40af8ba217d43de87b90c49000e4e8800311f902ae2538004815304b40fd40a78cda071c31240a584a643ec668409da21e13b2048c657121501be0d0819f020201ba041c1b904ca1b941bb4075873208ca038c8f111ee447c484406f87fa01c480c406d8022242a019c00d16e500b600285d7203a4294302814d201600b404e808b053d00c601884310456176c0418b4b006500c6041806f04b6029410d8075006201b4052806f055a1a0411c8090814b08ac7c1808280db01b404fceab0009024652c84d5148501d64fc84d513ed01be05780831c8e08aa036c9e509aa279a024cd3d1a9a34fc63f83a3009101660e6831b0e0e1afc199848d0319015e31f864102510156271807520f10146271833c800707dc0018432809f013c1cd83971955013e6ea83a3195100fe32b8004806b2174007402d85fe14fc74d8249005a098c02c811a805700fc507401b80fe01ba009c2e903c2126480682eb000a0ba40f08057009e190416680550af2182c06285fd059e3bc41ee802b0c863d1405581bf03721ae421d84c909520bac00282e9059e3bc40dc801b0c8240342538503006a2fb41fb855f002606ec22d8dd0806b1e9c01a81af00a2004e30c8012806b003c022858f006a258202bc3ad0119013e174900d03c2015c02781b909323d1202bc2e90c82001480682cd03c201542bc860b018a0f7432184a70932141c35c910f0099015665680a8809f0ba40f0900d059e0f74015864107ee0e1c24c829121ee002c57d808b014e015c876855b014a23e2026c0e511fe23d4026815711d100ae00082ec802b07c403680150bb61174015852504da14e4208401580da129403684a9002a027c05d805505a20934292804f00ba01b4743889b055211ac1da80bd0c51015604f82d10166174412680150a4a016402a805d00da02440ce8165028a221c31180bd98fa1f6205dc301002a149402c8b01013d00562ec892700da024405983e506c202ec7f0846b08ae02f412681450552005205ec0bb00da02440f880b307ca0aac56280391c9d02ee059806d0bb202440f883e506c240a431185f90c5600841458029033902de44e8f910c4502ce10d8b0680db01b42ec809f1ed228b429c83e5017e0dbc1659158813f07c4128906f160e17ec2e886248137027c1c983a1195101b6292805500b2026c05d806d019a3f6c8368d4b021202da036c1f1016602f41288b070bf601b205ecd4b043502ee274901f1ce9026e292805900aa02ec04d8fbb03ae1b9204dc0b303e202f41288b0701c2174404d40bd84363da42e88ab48177149402c8055019a042c83680b7861e0672058c1c308c102b6186903a8157411c14b80cb058100d62c78034808b011451f403594a2285401a8a44815307ac33740a59212163c48140a19412283c5038a1301d6282a04fcdcf0736329a04cc5851205025e30f815a81271bd4788408d8102022e065813e80df43d4025808100de403417480cb02061394435408988b2077a043c079001d021647484dd11f901ee324864b147d01e608f812114d101de44d8de080df012c494808080c743d403f8bf5016d01466a68cab029235c2026c8f311ee23d4474846912010116507890312b627ec60a8a4a807f275c1568a62807b242447882ad11ed00de245866e806b305450040338066300c51e4033899a12da018ca0909aa2832017c5c50b9a2772001c003050e09a46a9402d8bae03dc7de402b89d602a46ae4025876e08dc2db401f8c960f6a00bc5c721a5005606882b8800f0b2c05d816d000e0452009c39f144d00463298004801b190429d853d0639002648388f1120a242402888f4800b002418f8017002a00142758b81002a00142758f69001a002416480110156004c0998135003e00940d9811303420a4c160803d0829007e09982c9041600a41a580f71125004e0028015002202ac2f184eb002e274c81281a3041606d40f180cd0026042409390e31f0607f2008c015000a3da4004800d05920bbc0168011026a07740148353045200ac1f3801e80570024006822911ba02942bc4011805a))) (q (q (ReplayFast.packedGroup 6 0x411a010c75f009d0076806834d0621006600485d90ac6005c000862b0c4a0ebc3018019064640341f08c168033001401f82ff001217642b1862b227a39445b9863f0162019425140178012005c0008032802f006400b85d10156086c002801d0952006a00ec0090cd202ac7b48005007e0bfc01082e9023204cc25490cb003a003c00f80e91c5a01ba010c005007e0bfc16e82cf0cd2442c00ec29115f500660028b4b025e005c493821b0fae3da4445866b0996001c03d80a1066e081400e8a2e802f3da4004803f0bba233c1578033002e0b740cd80410812115404b8eb7056e00fc16e80090bba0abc002812f0c460c1419183bb03fe1f642548344802f001400485dd055e00cc01f82ff1ed2005c02f900d05d2110416682cf0146090c12e8ef104fa012c04b84a90031007651e8a4914aa03ac52c40199f4a003c003836d001600560dd80388017116c1d1839d028e3212004c005007e0bfc17080091ed234dc01690cb094e002c04b84711c5a04040d2819d0cd20054815827e802b002c01680091ed2001401f82ff094e432c23881011c5a0b5c14882e1002a00641e180c307563dec03340198012001401f82e1001600b47b482ff094e432c23881011c5a0694334829105b6018410d808a80170014004803f05fe00b4253803105220b6c00f807f003a0b847b4803d01d20a9c0108007001e176410980611bd6086c00580b1012a13bc00c8ba703a62d8200ec0091ed200fc16d8005068212a400e4009807e0b6c0028009068201347b783f5005a413410983770aae2c741e8404d80ba0b6c1a0801d09560ebc1ba8213041e155c86486690c5613b458e81a8803b01741b74009803a0024026837d07f63dba026c01d0012012c76f802d007b00fc16d801f01d20ddc007401d8156077a004c009003a00b62548004803b001401f82ff19320b6c03f801f219631ac253801d025e03a46ee800f080613b4864401d811e1124190832307c205dc71584ed003a233c8648f50801300b40048323000a0c8465783e1007e0b6c16281f3025e433404985dd119e029c04e4009807e0b6c1918005064232bc18881f30012432c14a807f021e04bc3504009800a04bc0a284110012233a016c005095200b201ccd6d194e05246a3402d807e0b6c002807f094e007c02c8005007e0b6c17082ff001e176410782170162156c02b83ec803f432c7ca83a50719005e2ee82b50c061892008c5dd0cde01944678669016900263348145228a0f2a003c051005e002448188f70022005c00385c50c920d0c72388f5007a00c4839401180a20042003c8fb000a00244818007120e016c17f8017052223f407588fe800f0014004890300a200bc0268051003e00f447d802f11ee002448185c5002e192448084d700b641cc47a802d0cb623fc01c890f05c2001a016c4d70012240c3248070803f01440178009120600b400f405b800a194c0484051800a129c02d89051d56014202dc00912061614254803480a323cc48080171ed223ec26b8009120619243d58399015e177448388f104361f7447a4017802e00244818649010a014403480051d5602bc47b84a700b501a6002890500d200d4004809880d3014404280170012240c32488f7025e12ac02dc9070ebe19642df8f0c80a3001475580110ebe23dc0048903002e021401785c50c920144786865d0cb223d448382cb018a0a6c02d4051805e002400f8902802300bc008890b0012240c026c58f004b12ac01a401f8b02241200bc011121612a447b831311ea0c6c47488fd063223c401a8009120616142c78905005e3da402f85dd169602e447d890111fe0e1448340098156005c0128f85002e009472388f1009a01a42ef89010c2223f432580310b32196410d88f5062a1dec3b080091bc643ac01a834f088a007c40f8eb0804b23f4325803100da194c3d588e90122009402889070cb223dc3af831b1e19014629c87df05b60f42012c04d0b7a172448384b111e1005e480804d0c2223f432588fb030a171c00b88e9004a241c32c87c111ed009603687ab0a721f7c012865b11fe048c092402587ca0d3c3ef82030ba614e400b88e911f623f43258025042623c200bc04d11f6171c48088fd0c9600c403684a9006a0d4402885d30bc2241c478821b0cb223d418a801f103e005a028c06d09520cfc01a88fb120223f432b805111fe0e141ca890709de14e40a083e5083239e41d44051957243f48829016809b23f4325806d120200bc2ec84a9006a04bc483865911ee013447d8deb087e17041c287c100f90136036802f1d56020c3d583310c060cd425485d907d200d40288f6901fe01343af80b706460f84027407d91fe2ae447440799e560162034c5c70b9223ec72388f080b3077c3af809a805f02ac52d8a1500fa289c034896109b20c6c0e6890903be00bc522864b025a316478681531d2d00be0958a1500d2258403e8a270156296c5228079146e00bc2ef8e8d148a285448480ab14b601a44b081cd063629440c18f0b0e6500be522864b025601f451380ab14b6242450a806903be25840e6831b09b2298c20b83551d8a31746e587330e621e5417085bb00b200ba03cc4d907e60d447484069921201f451380ab14b629143258031142a01e40e8806914020d0c51b8a7706a21d1c395815d05222942034c65d0626) (ReplayFast.packedGroup 5 0x75400e80e8800f000c008800700320b2c806838b21ea007c039801d001d00660038011013e00fc001801903620e2c2af82dd001e004c0234019813e000c00f800f00320784023401f800e00440018063001b3f542af800108de003400a4019800e039c00780070022027c001807308de140c0138f4509261914174802f00b2077409040078022027c01f800305c20b6c03f8019071601cc00f8077021a02c4003401f8032003c03f8011000601cc00ec46f0686016200cc03f00fe0b6c1708011013e000c807820f07ca0aec00c90cd043632640ef8006803300fc00182db05c2403c15d807f013e02c400c863f0362128c2878329019a3e94003c43b000d00667a583d08023027c01f801105b6225400bc55707a219140688caf09263d12008c09f007e002c19d88b500220d041748c0503aa177c795866b07ea00560ef80210069004604f803f00160cec45a80030c820b7416782cb1de231ac6ed80430a1e021c04f80032062157415d866921fe001c044843a8017001400581b10fb2125409282dd0025002e0f082ef0016260c8958ecd02a2059a005d04d04c2004a004c0030932102c01b4003800617f4002803f05fe005c004803b207e0e942be4003800a002c0978017001200ec001802d00220b2c80690cd02be07e2008c03f0032004416e81d500390046002803f05fe02c4025800b094e006400b80110cd600541fd8ace802b012c00a4011800a00fc17f80b1094e006400b85db0029000e002803f05fe005c253800b025e006400480031ede00b419e836d002202c400e808d002b0db40ef80070ebe005200ec019001e001401f84a7002e0b7487a801f00b1004616580dd2019000e334800b000a04bc00b800900760294254800b0032005c004803f00060b2c8068023003e3c0c6354003800a00fc17f8669000601947a24003800a00fc17f80b10032003c3348017094e077c005800901962c342878081156a18ac02a83f5008a001c3af80591f220d7c00183550071002e002812f002e002401f82ff0bba233c15780110c02180c00e82270646002c01d825c801717740028009055e0e640978019002e002c029803b06be15240db400b802e00144678009025e00fc2ee82af05fe00640088603003a0adc2a3804b0c02089c19180b10372025c03a825b000e002c01c80251a7a327c0a48d64804b153c4ad8049025a28fa005c0070ebe002c012401d8bba18ac141827d190e079a00cc0170012176400c82e7003200242ec82af066218044678b730a7a158c64b8017056e089c2a3832304b90066002803f001217642b182ff16e614f43208017192e029400c8b0d003a)) (q (ReplayFast.packedGroup 3 0x391c02c400b800600ac2c7802e8013027c01f800105b60e2c03f8003002e00d4074807908dd000604f803f00060044058800b0c820b7416780130002003403187df01e2157c2ae903106560024334801518d60562006c09f007e002c16e80130006021a005c03f013e000c006800f0032002c0234019801a027c00880b1071631ac001801900360ba4039813308de01dc57d806b1c890066006800f0716039c02c400d8716000c031800d07160d0400082e902a2018c0148c05002a177c3a74011800e0a9c04f82cb201a3b0c1c58c6b00221f7c22f80dd06be375c4df844707fe3012008d00d21ea0b2c1c58003001e) (ReplayFast.packedGroup 0 0x2ac00284a9007e000c003800105b601fc1c58009001e2254039846f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27938 : (runProg 6 (evenMask 217) (s27938,get4 s27938 0) p27938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h96 h106 h107 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4164 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R (R Z5112 u20 20) u84 84),Z859,Z859⟩,⟨Z1971,Z5736,Z1971,Z1971⟩,⟨(R u127 Z2859 127),(R Z7754 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4492,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5219,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6737,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3341⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5460,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6909,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3616⟩,⟨⟨Z653,(R Z4986 u96 96),Z653,Z653⟩,⟨(R Z1791 u43 43),(R (R Z5610 u96 96) u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2667 52),Z7222,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4204 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5132 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5772 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2920⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5252,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2233 107),Z6780,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3413⟩,⟨⟨(R u65 Z427 65),(R Z4823 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5500,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u108 Z2487 108),(R Z6995 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3689⟩,⟨⟨(R Z702 u94 94),Z5010,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u52 Z1834 52),(R Z5650 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2741,Z7295,Z2741,Z2741⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4358,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨Z2042,Z5830,Z2042,Z2042⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),Z4628,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5285,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2342 u125 125),Z6831,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨(R Z519 u43 43),(R Z4881 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),Z5529,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),Z5049,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,Z5681,Z1898,Z1898⟩,⟨(R u62 Z2780 62),Z7416,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4432 u96 96) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5179 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2070,Z6329,Z2070,Z2070⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z332 71),Z4710,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1328 90),Z5419,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2377 126),Z6885,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩,⟨⟨Z625,(R (R Z4918 u20 20) u84 84),Z625,Z625⟩,⟨Z1741,(R Z5587 u96 96),Z1741,Z1741⟩,⟨(R Z2611 u122 122),Z7158,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3806⟩,⟨⟨(R Z808 u96 96),(R (R Z5090 u20 20) u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7549,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4171 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R (R Z5117 u20 20) u84 84) u96 96) u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1975,Z5743,Z1975,Z1975⟩,⟨(R u127 Z2866 127),Z7809,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4503,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6743,Z2145,Z2145⟩,Z3355⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u31 31),(R Z5469 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 Z2441 127),Z6920,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3620⟩,⟨⟨Z675,(R Z4992 u106 106),Z675,Z675⟩,⟨(R u107 Z1805 107),(R (R Z5615 u96 96) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2672 52),Z7241,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5136 u20 20) u84 84),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5780 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z291,(R Z4564 u106 106),Z291,Z291⟩,⟨Z1184,Z5256,Z1184,Z1184⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6786,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3427⟩,⟨⟨Z436,(R (R Z4834 u76 76) u96 96),Z436,Z436⟩,⟨(R (R u95 Z1600 95) u96 96),(R Z5515 u96 96),(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u108 Z2498 108),Z7022,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3707⟩,⟨⟨(R u7 Z707 7),(R Z5016 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 Z1849 108),Z5657,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,Z7302,Z2757,Z2757⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4380,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5165 u20 20) u84 84),Z1056,Z1056⟩,⟨Z2052,Z5845,Z2052,Z2052⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4640,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5290,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2347 u125 125),(R Z6843 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3495⟩,⟨⟨Z548,(R Z4899 u76 76),Z548,Z548⟩,⟨(R u65 Z1703 65),Z5540,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z7075,Z2556,Z2556⟩,Z3760⟩,⟨⟨Z770,(R (R Z5059 u20 20) u84 84),Z770,Z770⟩,⟨Z1905,Z5685,Z1905,Z1905⟩,⟨(R u62 Z2787 62),Z7437,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4460 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z5184 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2074,Z6713,Z2074,Z2074⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5439 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z6889,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨Z631,Z4925,Z631,Z631⟩,⟨Z1754,(R Z5592 u96 96),Z1754,Z1754⟩,⟨(R u52 Z2620 52),Z7191,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R (R Z5096 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1949,(R Z5710 u106 106),Z1949,Z1949⟩,⟨Z2826,Z7661,Z2826,Z2826⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4177 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1984 7),Z5750,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z7824,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5235 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u44 44),Z6753,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3373⟩,⟨⟨Z387,(R Z4776 u76 76),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),Z5484,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,Z3645⟩,⟨⟨Z682,Z4997,Z682,Z682⟩,⟨Z1819,(R Z5630 u96 96),Z1819,Z1819⟩,⟨(R u52 Z2680 52),Z7265,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5142 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5786 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z296,(R Z4572 u106 106),Z296,Z296⟩,⟨(R Z1203 u20 20),Z5262,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,Z3441⟩,⟨⟨(R Z461 u26 26),(R Z4843 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5519 u96 96),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2512 57),Z7048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5033,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1859 108),(R Z5664 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2766 u125 125),Z7370,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4404,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5169 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2057,Z5858,Z2057,Z2057⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z324 71),Z4664,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z5299,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2356 62),Z6860,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3503⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨Z2585,Z7084,Z2585,Z2585⟩,Z3775⟩,⟨⟨Z777,(R (R (R Z5063 u20 20) u84 84) u106 106),Z777,Z777⟩,⟨Z1921,Z5690,Z1921,Z1921⟩,⟨(R u126 Z2800 126),Z7463,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4056⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4472,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R (R Z5190 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2078,Z6717,Z2078,Z2078⟩,Z3318⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1372 95),Z5447,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2403,Z6894,Z2403,Z2403⟩,Z3591⟩,⟨⟨Z641,Z4964,Z641,Z641⟩,⟨Z1761,(R Z5596 u96 96),Z1761,Z1761⟩,⟨Z2652,Z7197,Z2652,Z2652⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R (R Z5100 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z5715 u106 106),Z1954,Z1954⟩,⟨(R Z2850 u63 63),Z7712,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4184 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5127 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5766 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u52 Z2897 52)⟩,⟨⟨Z268,Z4540,Z268,Z268⟩,⟨(R u71 Z1165 71),Z5247,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6759,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3385⟩,⟨⟨(R u65 Z418 65),(R Z4810 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),Z5494,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6976,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3663⟩,⟨⟨Z691,(R Z5002 u106 106),Z691,Z691⟩,⟨Z1825,(R Z5644 u96 96),Z1825,Z1825⟩,⟨Z2719,Z7273,Z2719,Z2719⟩,Z3878⟩⟩,⟨⟨⟨Z35,Z4326,Z35,Z35⟩,⟨Z1032,(R (R Z5146 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z308 7),(R Z4582 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5266,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2320,Z6813,Z2320,Z2320⟩,Z3449⟩,⟨⟨Z493,(R Z4856 u76 76),Z493,Z493⟩,⟨(R u1 Z1672 1),Z5525,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z7062,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5039,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1879,(R Z5668 u106 106),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7406,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z5174 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2064,Z6111,Z2064,Z2064⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5304,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2364 62),Z6866,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3519⟩,⟨⟨Z615,(R (R Z4914 u20 20) u84 84),Z615,Z615⟩,⟨Z1730,Z5578,Z1730,Z1730⟩,⟨Z2605,Z7146,Z2605,Z2605⟩,Z3799⟩,⟨⟨Z799,(R (R Z5068 u20 20) u84 84),Z799,Z799⟩,⟨Z1928,Z5695,Z1928,Z1928⟩,⟨(R u126 Z2809 126),Z7474,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4092⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4486,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,Z5214,Z1121,Z1121⟩,⟨Z2082,Z6724,Z2082,Z2082⟩,Z3326⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1379 95),(R Z5454 u106 106),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6900,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3596⟩,⟨⟨Z649,Z4976,Z649,Z649⟩,⟨(R Z1787 u43 43),(R Z5603 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7204,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3840⟩,⟨⟨(R u65 Z851 65),(R (R Z5108 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z5730,Z1963,Z1963⟩,⟨Z2854,(R Z7741 u28 28),Z2854,Z2854⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4166 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5113 u20 20) u84 84),Z864,Z864⟩,⟨Z1972,Z5739,Z1972,Z1972⟩,⟨(R u127 Z2860 127),Z7798,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z194,Z4494,Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5222 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3351⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u127 Z2435 127),Z6911,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3617⟩,⟨⟨Z654,(R Z4988 u96 96),Z654,Z654⟩,⟨Z1794,(R (R Z5612 u96 96) u106 106),Z1794,Z1794⟩,⟨(R u52 Z2668 52),Z7224,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R Z5133 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5775 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z288,(R Z4558 u106 106),Z288,Z288⟩,⟨(R u71 Z1174 71),Z5253,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6782,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z4824 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5503,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u108 Z2491 108),(R Z6996 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3691⟩,⟨⟨(R Z703 u94 94),(R Z5013 u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1837 52),(R Z5653 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2743,Z7296,Z2743,Z2743⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4360,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1049,Z1049⟩,⟨Z2044,Z5832,Z2044,Z2044⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),Z4632,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5287,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2344 u125 125),Z6832,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨(R u107 Z535 107),(R Z4884 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),Z5530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7071,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5051,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1899,Z5682,Z1899,Z1899⟩,⟨(R u62 Z2781 62),Z7418,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1081,(R (R Z5180 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2071,Z6331,Z2071,Z2071⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z333 71),Z4712,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5428,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩,⟨⟨Z626,(R (R Z4919 u20 20) u84 84),Z626,Z626⟩,⟨Z1744,(R (R Z5588 u96 96) u106 106),Z1744,Z1744⟩,⟨(R (R Z2612 u116 116) u122 122),Z7183,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3808⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5091 u20 20) u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1943,Z5702,Z1943,Z1943⟩,⟨(R u126 Z2818 126),Z7613,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4172 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1976,Z5744,Z1976,Z1976⟩,⟨(R u127 Z2868 127),Z7811,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4506,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5231,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u44 44),Z6745,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3357⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1484 95),(R Z5470 u106 106),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 Z2443 127),Z6925,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3633⟩,⟨⟨Z676,Z4994,Z676,Z676⟩,⟨(R u107 Z1808 107),(R Z5625 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2674 52),Z7243,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R (R Z5138 u20 20) u84 84) u106 106),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5781 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z293,(R Z4566 u106 106),Z293,Z293⟩,⟨Z1196,(R Z5258 u106 106),Z1196,Z1196⟩,⟨(R u108 Z2285 108),Z6788,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3428⟩,⟨⟨Z440,(R (R Z4836 u76 76) u96 96),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5516 u96 96),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2504 u128 128),Z7040,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3708⟩,⟨⟨(R u7 Z710 7),(R Z5018 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1851,Z5659,Z1851,Z1851⟩,⟨Z2758,Z7306,Z2758,Z2758⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4384 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R (R Z5166 u20 20) u84 84),Z1058,Z1058⟩,⟨Z2053,Z5848,Z2053,Z2053⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z320 71),Z4642,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5294,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2348,Z6856,Z2348,Z2348⟩,Z3498⟩,⟨⟨Z551,(R Z4901 u76 76),Z551,Z551⟩,⟨(R u65 Z1704 65),(R Z5548 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,Z3762⟩,⟨⟨Z771,(R (R (R Z5060 u20 20) u84 84) u96 96),Z771,Z771⟩,⟨Z1914,Z5687,Z1914,Z1914⟩,⟨(R u62 Z2789 62),(R Z7445 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1093,(R (R Z5185 u20 20) u84 84),Z1093,Z1093⟩,⟨Z2075,Z6714,Z2075,Z2075⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4737 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5440 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨Z632,Z4934,Z632,Z632⟩,⟨Z1757,(R Z5593 u96 96),Z1757,Z1757⟩,⟨(R u52 Z2623 52),(R Z7192 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3825⟩,⟨⟨(R u1 Z817 1),(R (R Z5097 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1950,(R Z5712 u106 106),Z1950,Z1950⟩,⟨(R Z2847 u63 63),Z7668,(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4178 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1986 7),(R Z5761 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2884 52),Z7826,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4526,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5243 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R Z4780 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1504 62),Z5485,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2463,Z6939,Z2463,Z2463⟩,Z3647⟩,⟨⟨Z683,Z4998,Z683,Z683⟩,⟨(R u52 Z1821 52),(R Z5635 u96 96),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2683 52),Z7266,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5143 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z5819,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z304 7),(R Z4576 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5263,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2316,(R Z6808 u28 28),Z2316,Z2316⟩,Z3443⟩,⟨⟨(R u90 Z472 90),(R Z4844 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5521,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z7053,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1862 108),(R Z5665 u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2767 u125 125),Z7378,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4408,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5170 u20 20) u84 84),Z1072,Z1072⟩,⟨Z2058,Z5860,Z2058,Z2058⟩,Z3071⟩,⟨⟨(R u71 Z325 71),Z4666,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),Z6862,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4909 u20 20) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1724,Z5573,Z1724,Z1724⟩,⟨Z2592,Z7107,Z2592,Z2592⟩,Z3776⟩,⟨⟨Z780,(R (R Z5065 u20 20) u84 84),Z780,Z780⟩,⟨Z1923,Z5691,Z1923,Z1923⟩,⟨(R u126 Z2803 126),Z7465,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4068⟩⟩,⟨⟨⟨Z163,(R Z4474 u106 106),Z163,Z163⟩,⟨Z1105,(R Z5209 u96 96),Z1105,Z1105⟩,⟨Z2079,Z6719,Z2079,Z2079⟩,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1373 95),Z5448,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2405,Z6895,Z2405,Z2405⟩,Z3593⟩,⟨⟨Z644,(R Z4966 u96 96),Z644,Z644⟩,⟨(R Z1762 u106 106),(R (R Z5598 u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2655,Z7199,Z2655,Z2655⟩,Z3833⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5725,Z1957,Z1957⟩,⟨(R Z2851 u63 63),Z7713,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z5128 u20 20) u84 84) u106 106),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5768 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2902 u64 64)⟩,⟨⟨Z269,Z4542,Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z5248 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6764,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R Z4811 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1516 62),Z5495,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6985,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3670⟩,⟨⟨Z696,Z5005,Z696,Z696⟩,⟨(R u52 Z1828 52),(R Z5645 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2729,Z7275,Z2729,Z2729⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4330 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1038,Z1038⟩,⟨Z2035,Z5825,Z2035,Z2035⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z309 7),(R Z4584 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5270 u106 106),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2332,Z6818,Z2332,Z2332⟩,Z3454⟩,⟨⟨Z499,(R Z4857 u76 76),Z499,Z499⟩,⟨(R u65 Z1689 65),Z5526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7063,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1894,(R Z5669 u106 106),Z1894,Z1894⟩,⟨Z2772,Z7412,Z2772,Z2772⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4421 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5175 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2067,Z6305,Z2067,Z2067⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4698,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z5307,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2365 62),Z6868,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3521⟩,⟨⟨Z618,(R (R Z4915 u20 20) u84 84),Z618,Z618⟩,⟨Z1732,Z5581,Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u122 122),Z7147,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3801⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5069 u20 20) u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u126 Z2812 126),Z7539,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4094⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4489,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1123 u94 94),Z5215,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,Z5456,Z1381,Z1381⟩,⟨(R (R Z2427 u43 43) u63 63),Z6903,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3613⟩,⟨⟨Z650,Z4977,Z650,Z650⟩,⟨Z1788,(R Z5604 u96 96),Z1788,Z1788⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7217 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3841⟩,⟨⟨(R u65 Z853 65),(R (R Z5109 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,Z5733,Z1965,Z1965⟩,⟨Z2855,(R Z7742 u28 28),Z2855,Z2855⟩,(R (R Z4158 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4168 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5115 u20 20) u84 84) u96 96),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1973,Z5740,Z1973,Z1973⟩,⟨(R u127 Z2862 127),Z7800,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4501,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5223,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u31 31),(R Z5467 u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6912,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3618⟩,⟨⟨Z657,(R Z4989 u96 96),Z657,Z657⟩,⟨Z1797,(R (R Z5613 u96 96) u106 106),Z1797,Z1797⟩,⟨(R u52 Z2669 52),Z7227,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4216 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5134 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5777 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z289,(R Z4560 u106 106),Z289,Z289⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5254,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3424⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5506,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u108 Z2493 108),Z7009,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3694⟩,⟨⟨(R Z704 u94 94),(R Z5014 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1845,Z5655,Z1845,Z1845⟩,⟨Z2744,Z7300,Z2744,Z2744⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4372 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R (R Z5154 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z317 7),Z4636,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨(R Z2345 u125 125),(R Z6840 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3488⟩,⟨⟨(R Z540 u76 76),(R Z4896 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),Z5537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R Z7072 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5052,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1902,Z5683,Z1902,Z1902⟩,⟨(R u62 Z2783 62),Z7427,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5181 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2072,Z6509,Z2072,Z2072⟩,(R u62 Z3193 62)⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5432 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩,⟨⟨Z628,Z4923,Z628,Z628⟩,⟨Z1750,(R Z5590 u96 96),Z1750,Z1750⟩,⟨Z2613,Z7188,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5092 u20 20) u84 84) u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1945,Z5703,Z1945,Z1945⟩,⟨Z2821,Z7636,Z2821,Z2821⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4174 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R (R Z5120 u20 20) u84 84) u96 96),Z897,Z897⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨(R u127 Z2869 127),Z7818,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4514 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5232,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u44 44),Z6749,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3359⟩,⟨⟨(R u71 Z370 71),(R Z4772 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 Z1485 95),Z5481,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6926,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3642⟩,⟨⟨Z678,Z4995,Z678,Z678⟩,⟨Z1814,(R Z5628 u96 96),Z1814,Z1814⟩,⟨(R u52 Z2677 52),Z7247,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5140 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5783 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2938 57)⟩,⟨⟨Z294,(R Z4568 u106 106),Z294,Z294⟩,⟨Z1197,Z5260,Z1197,Z1197⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z6790,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,Z3430⟩,⟨⟨Z453,(R (R Z4839 u76 76) u106 106),Z453,Z453⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5517 u96 96),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2507,Z7042,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u7 Z714 7),(R Z5019 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1853 108),Z5660,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2761,Z7332,Z2761,Z2761⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z5167 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2054,Z5850,Z2054,Z2054⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z321 71),Z4644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5295,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2351 62),Z6857,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3500⟩,⟨⟨Z557,(R (R Z4904 u20 20) u84 84),Z557,Z557⟩,⟨Z1706,Z5562,Z1706,Z1706⟩,⟨(R u52 Z2572 52),Z7077,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3763⟩,⟨⟨Z774,(R (R Z5061 u20 20) u84 84),Z774,Z774⟩,⟨Z1919,Z5688,Z1919,Z1919⟩,⟨(R u62 Z2790 62),(R Z7446 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,(R (R Z5187 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2076,Z6715,Z2076,Z2076⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z4738 u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5441 u96 96),Z1341,Z1341⟩,⟨(R Z2396 u106 106),(R Z6891 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3574⟩,⟨⟨Z635,Z4935,Z635,Z635⟩,⟨(R Z1759 u106 106),(R Z5594 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2632,Z7194,Z2632,Z2632⟩,Z3827⟩,⟨⟨(R u1 Z823 1),(R (R Z5098 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z5713 u106 106),Z1951,Z1951⟩,⟨Z2848,Z7672,Z2848,Z2848⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4180 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R (R Z5124 u20 20) u84 84) u96 96),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z5764 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u52 Z2885 52)⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5244 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6756,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),Z5488,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6940,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3649⟩,⟨⟨Z685,Z4999,Z685,Z685⟩,⟨Z1822,(R Z5636 u96 96),Z1822,Z1822⟩,⟨(R u52 Z2687 52),Z7267,(R u52 Z2687 52),(R u52 Z2687 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5144 u20 20) u84 84),Z969,Z969⟩,⟨(R u71 Z2023 71),Z5820,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z305 7),(R Z4578 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,Z5264,Z1212,Z1212⟩,⟨Z2318,Z6810,Z2318,Z2318⟩,Z3445⟩,⟨⟨(R u90 Z483 90),(R Z4846 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),(R Z5522 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z7056,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3733⟩,⟨⟨(R u71 Z733 71),Z5036,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1867 u116 116),(R Z5666 u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2769 u125 125),Z7398,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4410,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R (R Z5172 u20 20) u84 84),Z1073,Z1073⟩,⟨Z2059,Z5863,Z2059,Z2059⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z326 71),Z4668,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2360 62),Z6863,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3506⟩,⟨⟨Z599,(R (R Z4910 u20 20) u84 84),Z599,Z599⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨Z2593,Z7112,Z2593,Z2593⟩,Z3778⟩,⟨⟨Z783,(R (R Z5066 u20 20) u84 84),Z783,Z783⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z7469,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4080⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4476 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1109,Z5210,Z1109,Z1109⟩,⟨Z2080,Z6720,Z2080,Z2080⟩,Z3321⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z5449,Z1375,Z1375⟩,⟨(R Z2423 u43 43),Z6896,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3594⟩,⟨⟨Z646,Z4967,Z646,Z646⟩,⟨(R Z1763 u106 106),(R Z5600 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z7202,Z2658,Z2658⟩,Z3835⟩,⟨⟨(R u65 Z847 65),(R (R Z5103 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z5728,Z1961,Z1961⟩,⟨Z2852,Z7717,Z2852,Z2852⟩,(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5130 u20 20) u84 84),Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5769 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2907⟩,⟨⟨Z270,Z4544,Z270,Z270⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5250,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6772,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R (R Z4813 u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),Z5496,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2481 108),Z6986,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3675⟩,⟨⟨(R Z699 u94 94),Z5007,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u52 Z1830 52),(R Z5647 u96 96),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2735,Z7278,Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1041,Z1041⟩,⟨Z2036,Z5826,Z2036,Z2036⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z312 7),Z4622,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1231 u84 84),(R Z5273 u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,Z6822,Z2334,Z2334⟩,Z3456⟩,⟨⟨Z514,(R (R Z4866 u76 76) u106 106),Z514,Z514⟩,⟨(R u65 Z1692 65),Z5527,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R u71 Z742 71),Z5045,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1895,(R Z5670 u106 106),Z1895,Z1895⟩,⟨(R u62 Z2774 62),(R Z7413 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5176 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2068,Z6319,Z2068,Z2068⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z330 71),Z4700,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),Z5308,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2367 62),Z6869,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3527⟩,⟨⟨Z620,(R (R Z4916 u20 20) u84 84),Z620,Z620⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u122 122),Z7153,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3803⟩,⟨⟨(R Z806 u76 76),(R (R Z5070 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1931,Z5698,Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z7541,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4096⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4490,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),Z5216,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u123 123),Z5458,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2428 107),Z6905,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3614⟩,⟨⟨Z651,(R Z4979 u96 96),Z651,Z651⟩,⟨(R Z1789 u43 43),(R Z5605 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7219,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3854⟩,⟨⟨(R u65 Z854 65),(R (R Z5110 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z5734,Z1966,Z1966⟩,⟨(R u127 Z2856 127),(R Z7743 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4170 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1974,Z5741,Z1974,Z1974⟩,⟨(R u127 Z2865 127),Z7803,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4502,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5225 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u31 31),(R Z5468 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u107 Z2440 107),Z6917,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3619⟩,⟨⟨Z663,Z4991,Z663,Z663⟩,⟨(R u107 Z1799 107),(R (R Z5614 u96 96) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2671 52),Z7240,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4224,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5135 u20 20) u84 84),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5779 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2928 u128 128)⟩,⟨⟨Z290,(R Z4562 u106 106),Z290,Z290⟩,⟨Z1182,Z5255,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6785,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R (R Z4830 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5509 u96 96),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2495,Z7017,Z2495,Z2495⟩,Z3696⟩,⟨⟨Z705,(R Z5015 u106 106),Z705,Z705⟩,⟨(R u108 Z1846 108),Z5656,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2749,Z7301,Z2749,Z2749⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1054,Z1054⟩,⟨Z2051,Z5835,Z2051,Z2051⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z318 71),Z4638,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u125 125),(R Z6841 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨Z547,(R Z4898 u76 76),Z547,Z547⟩,⟨(R u65 Z1701 65),Z5539,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7074,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨Z1903,Z5684,Z1903,Z1903⟩,⟨(R u62 Z2786 62),Z7428,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4458 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1084,(R (R Z5183 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2073,Z6513,Z2073,Z2073⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4722,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5436 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u126 Z2388 126),Z6888,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨Z629,(R Z4924 u96 96),Z629,Z629⟩,⟨Z1751,(R Z5591 u96 96),Z1751,Z1751⟩,⟨(R u52 Z2619 52),Z7189,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3823⟩,⟨⟨Z811,(R (R Z5095 u20 20) u84 84),Z811,Z811⟩,⟨Z1948,(R Z5709 u106 106),Z1948,Z1948⟩,⟨Z2825,(R Z7646 u28 28),Z2825,Z2825⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4176 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1981 7),Z5748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,Z7822,Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4516 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5233,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z6751,Z2161,Z2161⟩,Z3372⟩,⟨⟨Z386,(R Z4773 u76 76),Z386,Z386⟩,⟨(R u95 Z1487 95),Z5482,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6933,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3644⟩,⟨⟨Z679,Z4996,Z679,Z679⟩,⟨Z1818,(R Z5629 u96 96),Z1818,Z1818⟩,⟨(R u52 Z2678 52),(R Z7250 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4242,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5141 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5784 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z295,(R Z4570 u106 106),Z295,Z295⟩,⟨Z1198,Z5261,Z1198,Z1198⟩,⟨Z2295,Z6794,Z2295,Z2295⟩,Z3437⟩,⟨⟨Z455,(R Z4841 u76 76),Z455,Z455⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5518 u96 96),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1855 108),Z5661,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2764,(R Z7355 u28 28),Z2764,Z2764⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4400,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5168 u20 20) u84 84),Z1067,Z1067⟩,⟨Z2055,Z5857,Z2055,Z2055⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),Z4654,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5296,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2354 62),Z6858,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3501⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4907 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R u52 Z2576 52),Z7083,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3764⟩,⟨⟨Z775,(R (R Z5062 u20 20) u84 84),Z775,Z775⟩,⟨Z1920,Z5689,Z1920,Z1920⟩,⟨(R u62 Z2792 62),Z7461,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,(R (R Z5188 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2077,Z6716,Z2077,Z2077⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4746 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5443,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,Z3589⟩,⟨⟨Z638,Z4963,Z638,Z638⟩,⟨(R Z1760 u106 106),(R Z5595 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2651,Z7195,Z2651,Z2651⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R Z5099 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,(R Z5714 u106 106),Z1953,Z1953⟩,⟨(R Z2849 u63 63),Z7705,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4182 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1990 7),(R Z5765 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2888⟩,⟨⟨Z267,Z4532,Z267,Z267⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5245 u96 96),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6757,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3384⟩,⟨⟨(R u65 Z415 65),(R Z4801 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1510 62),Z5491,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6941,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3651⟩,⟨⟨Z687,Z5000,Z687,Z687⟩,⟨(R u52 Z1824 52),(R Z5641 u96 96),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7269,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5145 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2024,Z5821,Z2024,Z2024⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z306 7),(R Z4580 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,Z5265,Z1224,Z1224⟩,⟨Z2319,Z6811,Z2319,Z2319⟩,Z3446⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4847 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1666 1),Z5524,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z7061,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R Z5667 u106 106),Z1871,Z1871⟩,⟨(R Z2770 u125 125),Z7404,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4412,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R (R Z5173 u20 20) u84 84),Z1074,Z1074⟩,⟨Z2062,Z5869,Z2062,Z2062⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4674,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2362 62),Z6864,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3517⟩,⟨⟨Z609,(R (R (R Z4911 u20 20) u84 84) u106 106),Z609,Z609⟩,⟨Z1729,Z5577,Z1729,Z1729⟩,⟨Z2596,Z7145,Z2596,Z2596⟩,Z3782⟩,⟨⟨Z788,(R (R Z5067 u20 20) u84 84),Z788,Z788⟩,⟨Z1925,Z5694,Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z7471,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4482,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨Z2081,Z6723,Z2081,Z2081⟩,Z3322⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1378 95),Z5451,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2425 u63 63),Z6898,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3595⟩,⟨⟨Z647,Z4973,Z647,Z647⟩,⟨(R Z1764 u106 106),(R Z5601 u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7203,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3837⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,Z5729,Z1962,Z1962⟩,⟨(R u127 Z2853 127),Z7718,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4202 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5131 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5771 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914⟩,⟨⟨Z285,Z4545,Z285,Z285⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390⟩,⟨⟨(R u65 Z424 65),(R Z4814 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5497,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u108 Z2485 108),(R Z6993 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3677⟩,⟨⟨(R Z701 u94 94),Z5009,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1831,(R Z5648 u96 96),Z1831,Z1831⟩,⟨Z2740,Z7286,Z2740,Z2740⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4354,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1044,Z1044⟩,⟨Z2041,Z5829,Z2041,Z2041⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),Z4624,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u96 96),(R Z5274 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2336,Z6823,Z2336,Z2336⟩,Z3458⟩,⟨⟨(R Z515 u43 43),(R Z4880 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1694 65),Z5528,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7069,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5048,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1897,Z5680,Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z7415,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4424 u96 96),Z88,Z88⟩,⟨Z1078,(R (R Z5178 u20 20) u84 84),Z1078,Z1078⟩,⟨Z2069,Z6323,Z2069,Z2069⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z331 71),Z4702,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1322 90),Z5310,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2368 62),Z6884,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3531⟩,⟨⟨Z621,(R (R Z4917 u20 20) u84 84),Z621,Z621⟩,⟨Z1739,Z5584,Z1739,Z1739⟩,⟨(R (R Z2610 u116 116) u122 122),Z7155,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3805⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5071 u20 20) u84 84),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1936,Z5699,Z1936,Z1936⟩,⟨(R u126 Z2815 126),Z7547,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4491,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5218,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6733,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),Z5459,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 Z2430 127),Z6906,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3615⟩,⟨⟨Z652,(R Z4985 u96 96),Z652,Z652⟩,⟨(R Z1790 u43 43),(R Z5606 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2665 u123 123),Z7220,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3858⟩,⟨⟨(R u65 Z856 65),(R (R Z5111 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z5735,Z1968,Z1968⟩,⟨Z2857,(R Z7751 u28 28),Z2857,Z2857⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27938 ok27938)
